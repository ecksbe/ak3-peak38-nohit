/* Search driver: complete frontiers, no depths or checkpoints.
   opusx ox14r: optional --dm side array (depth mod 3 + 1 per entry), --dmcheck, and a route rebuild from dm codes on a hit. */
#define BLOCK_KEYS 65536
typedef struct { u64 *a; size_t n; } keyblock;
typedef struct { keyblock *a; size_t n, cap; u64 count; } frontier;
static void fblock(frontier *f, keyblock b) {
    if(f->n==f->cap){f->cap=f->cap?2*f->cap:16;f->a=xrealloc(f->a,f->cap*sizeof *f->a);}
    f->a[f->n++]=b;f->count+=b.n;
}
static void fpush(frontier *f,u64 k) {
    if(!f->n || f->a[f->n-1].n==BLOCK_KEYS){keyblock b={xmalloc(BLOCK_KEYS*8),0};fblock(f,b);}
    f->a[f->n-1].a[f->a[f->n-1].n++]=k;f->count++;
}
static void ffree(frontier *f){for(size_t i=0;i<f->n;i++)free(f->a[i].a);free(f->a);memset(f,0,sizeof *f);}
static void fmerge(frontier *dst,frontier *src){for(size_t i=0;i<src->n;i++)fblock(dst,src->a[i]);free(src->a);memset(src,0,sizeof *src);}
static void house_pair(u64 key,word *a,int *na,word *b,int *nb) {
    word x,y;int nx,ny;unpack2(key,&x,&nx,&y,&ny);cw ca[8],cb[8],bf={0,0},bs={0,0};cm_all(x,nx,ca);cm_all(y,ny,cb);
    int first=1;for(int m=0;m<8;m++){cw f=ca[m],s=cb[m];if(cwcmp(f,s)>0){cw t=f;f=s;s=t;}int c=first?-1:cwcmp(f,bf);if(c<0 || (!c&&cwcmp(s,bs)<0)){bf=f;bs=s;first=0;}}
    *a=cw_right(bf);*b=cw_right(bs);*na=bf.n;*nb=bs.n;
}
static void print_house(u64 key,void *ctx) {
    FILE *f=ctx;word a,b;int na,nb;char sa[80],sb[80];house_pair(key,&a,&na,&b,&nb);fmt_word(a,na,sa);fmt_word(b,nb,sb);if(fprintf(f,"%s %s\n",sa,sb)<0)qfatal("dump write");
}
typedef struct {u64 i0,i1,j0,j1;} task;
typedef struct search search;
typedef struct {
    search *b; scratch sc; exctx ex; frontier next;
    u64 raw[MAXH+1],classes,pending;
} sw;
struct search {
    qdict dict;frontier cur;u64 work,nwork,target,cap,split_min;int peak,threads,stop,split,dmc;
    exctx shared;task *tasks;size_t ntasks,ctasks;
};
static int PFD=0,PREFAULT=0;   /* opusx P15p: --prefetch D, --prefault */
static void insert_neighbours(sw *w) {
    search *b=w->b;size_t nn=w->sc.out.n;const u64 *oa=w->sc.out.a;
    if(PFD)for(size_t j=0;j<(size_t)PFD&&j<nn;j++)qprefetch(&b->dict,oa[j]);
    for(size_t i=0;i<nn;i++){
        if(PFD&&i+PFD<nn)qprefetch(&b->dict,oa[i+PFD]);
        u64 key=oa[i];
        if(qop_dm(&b->dict,key,1,b->dmc)==1){
            fpush(&w->next,key);
            if(++w->pending>=1024){__atomic_add_fetch(&b->dict.count,w->pending,__ATOMIC_RELAXED);w->pending=0;}
            if(key==b->target)__atomic_store_n(&b->stop,1,__ATOMIC_RELAXED);
            if(__atomic_load_n(&b->dict.count,__ATOMIC_RELAXED)+w->pending>=b->cap){int expect=0;__atomic_compare_exchange_n(&b->stop,&expect,2,0,__ATOMIC_RELAXED,__ATOMIC_RELAXED);}
        }
    }
}
static void *search_worker(void *arg) {
    sw *w=arg;search *b=w->b;
    for(;;){
        if(__atomic_load_n(&b->stop,__ATOMIC_RELAXED))break;
        u64 u=__atomic_fetch_add(&b->work,1,__ATOMIC_RELAXED);if(u>=b->nwork)break;
        if(b->split){task t=b->tasks[u];emit_reset(&w->sc);expand_range(&b->shared,t.i0,t.i1,t.j0,t.j1,&w->sc,w->raw);insert_neighbours(w);}
        else{
            keyblock k=b->cur.a[u/(BLOCK_KEYS/64)];size_t lo=(u%(BLOCK_KEYS/64))*64,hi=lo+64;if(hi>k.n)hi=k.n;
            for(size_t i=lo;i<hi && !__atomic_load_n(&b->stop,__ATOMIC_RELAXED);i++){
                u64 key=k.a[i];if(est_pairs(key,b->peak)>b->split_min)continue;
                expand_full(&w->ex,key,b->peak,&w->sc,w->raw);w->classes++;insert_neighbours(w);
                /* The frontier is private work storage, not the visited set.
                 * Zero processed cells so deferred large keys need no copy. */
                k.a[i]=0;
            }
        }
    }
    if(w->pending){__atomic_add_fetch(&b->dict.count,w->pending,__ATOMIC_RELAXED);w->pending=0;}
    return NULL;
}
static void work_threads(search *b,sw *ws){
    pthread_t th[256];b->work=0;
    if(b->threads==1){search_worker(ws);return;}
    for(int i=0;i<b->threads;i++)if(pthread_create(&th[i],NULL,search_worker,&ws[i]))qfatal("pthread_create");
    for(int i=0;i<b->threads;i++)if(pthread_join(th[i],NULL))qfatal("pthread_join");
}
static void tpush(search *b,u64 i0,u64 i1,u64 j0,u64 j1){
    if(b->ntasks==b->ctasks){b->ctasks=b->ctasks?b->ctasks*2:1024;b->tasks=xrealloc(b->tasks,b->ctasks*sizeof *b->tasks);}
    b->tasks[b->ntasks++]=(task){i0,i1,j0,j1};
}
static void split_tasks(search *b){
    exctx *x=&b->shared;size_t i=0;b->ntasks=0;
    while(i<x->CA.len){u64 p=x->cble[b->peak-x->CA.n[i]];
        if(p>65536){for(u64 j=0;j<p;j+=65536)tpush(b,i,i+1,j,j+65536<p?j+65536:p);i++;continue;}
        size_t lo=i;u64 n=0;while(i<x->CA.len && n+x->cble[b->peak-x->CA.n[i]]<=65536){n+=x->cble[b->peak-x->CA.n[i]];i++;}
        if(i==lo)qfatal("split progress");
        tpush(b,lo,i,0,UINT64_MAX);
    }
}
/* opusx ox14r: full dm integrity scan at the end of a --dmcheck run: every occupied slot holds a code, every free slot holds 0,
   and the code histogram equals the per-level counts recorded during the search */
static u64 dm_scan(const qdict *d,const u64 want[4],u64 got[4]){
    u64 bad=0;got[0]=got[1]=got[2]=got[3]=0;
    for(u64 i=0;i<d->nb;i++){const u32 *p=(const u32 *)(d->b+i*d->stride);unsigned n=*p;if(n>(unsigned)d->cap)qfatal("dm scan: locked/corrupt bucket");
        for(unsigned j=0;j<(unsigned)d->cap;j++){int c=qdm_slot_get(d,i*(u64)d->cap+j);if(j<n)got[c]++;else if(c)bad++;}}
    for(u64 i=0;i<d->oslots;i++){int c=qdm_slot_get(d,d->nb*(u64)d->cap+i);if(d->overflow[i])got[c]++;else if(c)bad++;}
    for(u64 k=(d->dmslots>>2)<<2;k<((d->dmslots+3)>>2)<<2;k++)if(k>=d->dmslots && qdm_slot_get(d,k))bad++;
    bad+=got[0];
    for(int c=1;c<4;c++)if(got[c]!=want[c])bad++;
    return bad;
}
static int search_run(word a,int na,word c,int nc,int peak,int nth,int bits,int qcap,int olg,u64 cap,u64 split_min,const char *dump,const char *levels,int dmod,int dmcheck,const char *route,const char *cid){
    search b={0};b.peak=peak;b.threads=nth;b.cap=cap;b.split_min=split_min;b.target=canon_state(2,1,3,1);
    qinit(&b.dict,bits,qcap,olg);if(PREFAULT){double tp=now_s();qprefault(&b.dict,nth);fprintf(stderr,"[prefault] %.1f GiB in %.1f s\n",(double)(b.dict.nb*b.dict.stride)/(1ULL<<30),now_s()-tp);}if(dmod)qdm_init(&b.dict);
    if(TOTOFF[peak+1]>b.dict.mask)qfatal("dictionary domain cannot represent this peak");
    u64 start=canon_state(a,na,c,nc);qop_dm(&b.dict,start,1,dmod?1:0);u64 dmwant[4]={0,1,0,0},dmbad=0,dmchecked=0;b.dict.batched=1;fpush(&b.cur,start);if(start==b.target)b.stop=1;
    sw *ws=xcalloc(nth,sizeof *ws);for(int i=0;i<nth;i++){ws[i].b=&b;scratch_init(&ws[i].sc);}
    u64 raw[MAXH+1]={0},classes=0;int depth=0;double t0=now_s();mark_t m0=mark_now();
    FILE *lv=levels?fopen(levels,"w"):NULL;if(levels&&!lv)qfatal("level log open");
    while(b.cur.count && !b.stop){
        u64 before=b.dict.count;double tl=now_s();
        for(int i=0;i<nth;i++){memset(ws[i].raw,0,sizeof ws[i].raw);ws[i].classes=0;}
        b.dmc=dmod?((depth+1)%3)+1:0;
        b.split=0;b.nwork=b.cur.n*(BLOCK_KEYS/64);work_threads(&b,ws);
        b.split=1;
        for(size_t block=0;block<b.cur.n && !b.stop;block++) {
            keyblock current=b.cur.a[block];
            for(size_t i=0;i<current.n && !b.stop;i++)if(current.a[i]) {
                ex_prep(&b.shared,current.a[i],peak);split_tasks(&b);b.nwork=b.ntasks;work_threads(&b,ws);ws[0].classes++;
            }
        }
        ex_free(&b.shared);
        frontier next={0};for(int i=0;i<nth;i++){fmerge(&next,&ws[i].next);classes+=ws[i].classes;for(int j=0;j<=peak;j++)raw[j]+=ws[i].raw[j];}
        u64 added=b.dict.count-before;if(added!=next.count)qfatal("frontier insertion count mismatch");
        if(dmod)dmwant[b.dmc]+=added;
        if(dmod&&dmcheck){u64 bad=0;for(size_t q=0;q<next.n;q++)for(size_t r=0;r<next.a[q].n;r++){if(qdm_get(&b.dict,next.a[q].a[r])!=b.dmc)bad++;dmchecked++;}
            if(bad){fprintf(stderr,"DMCHECK level %d keys %llu mismatches %llu FAIL\n",depth+1,(unsigned long long)next.count,(unsigned long long)bad);die_overflow("dm-check-level",(long)bad,(long)next.count);}
            if(qdm_get(&b.dict,start)!=1){fprintf(stderr,"DMCHECK start key code changed FAIL\n");die_overflow("dm-check-start",qdm_get(&b.dict,start),1);}}
        if(lv){fprintf(lv,"{\"depth\":%d,\"frontier\":%llu,\"new\":%llu,\"keys\":%llu,\"wall_s\":%.6f,\"rss_gb\":%.6f,\"overflow\":%llu}\n",depth,(unsigned long long)b.cur.count,(unsigned long long)added,(unsigned long long)b.dict.count,now_s()-tl,rss_gb(),(unsigned long long)b.dict.ocount);fflush(lv);}
        ffree(&b.cur);b.cur=next;depth++;
    }
    if(lv && fclose(lv))qfatal("level log close");
    if(dmod&&dmcheck){u64 got[4];dmbad=dm_scan(&b.dict,dmwant,got);
        fprintf(stderr,"DMCHECK end keys %llu level-checked %llu codes %llu/%llu/%llu want %llu/%llu/%llu bad %llu %s\n",(unsigned long long)b.dict.count,(unsigned long long)dmchecked,(unsigned long long)got[1],(unsigned long long)got[2],(unsigned long long)got[3],(unsigned long long)dmwant[1],(unsigned long long)dmwant[2],(unsigned long long)dmwant[3],(unsigned long long)dmbad,dmbad?"FAIL":"PASS");
        if(dmbad)die_overflow("dm-check-end",(long)dmbad,(long)b.dict.count);}
    char rmsg[256]="";int rrc=-100,rpk=0;ivec rpath={0};
    if(b.stop==1&&dmod){rrc=recover_route(&b.dict,a,na,c,nc,peak,start,b.target,depth,&rpath,&rpk,rmsg,sizeof rmsg);
        fprintf(stderr,"[route] rc %d %s length %zu peak %d %.1fs\n",rrc,rmsg,rpath.n,rpk,REC_SECONDS);
        if(!rrc&&route){char tmp[1100];snprintf(tmp,sizeof tmp,"%s.tmp",route);FILE *pf=fopen(tmp,"w");if(!pf)qfatal("route open");char s0[90],s1[90];fmt_word(a,na,s0);fmt_word(c,nc,s1);
            fprintf(pf,"{\"cid\":\"%s\",\"start\":[\"%s\",\"%s\"],\"hT\":%d,\"hF\":%d,\"length\":%zu,\"peak\":%d,\"moves\":[",cid?cid:"start",s0,s1,peak,peak,rpath.n,rpk);
            for(size_t k=0;k<rpath.n;k++)fprintf(pf,"%s%d",k?",":"",rpath.a[k]);
            fprintf(pf,"]}\n");fflush(pf);fsync(fileno(pf));if(fclose(pf))qfatal("route close");if(rename(tmp,route))qfatal("route rename");}}
    u64 total=0;for(int i=0;i<=peak;i++)total+=raw[i];mark_t m1=mark_now();
    printf("{\"engine\":\"ox14r-opusx\",\"p15\":\"prefetch %d prefault %d\",\"dm\":%d,\"dm_bytes\":%llu,",PFD,PREFAULT,dmod,(unsigned long long)(dmod?(b.dict.dmslots+3)/4:0));printf("\"keyfmt\":\"%s\",\"peak\":%d,\"status\":\"%s\",\"classes\":%llu,\"classes_expanded\":%llu,\"raw\":%llu,\"levels\":%d,\"wall_s\":%.6f,\"cpu_s\":%.6f,\"maxrss_gb\":%.6f,\"overflow\":%llu,\"primary_bytes\":%llu,\"overflow_bytes\":%llu,\"raw_by_len\":[",KEYFMT,peak,b.stop==1?"hit_pending_route":b.stop==2?"truncated":"nohit",(unsigned long long)b.dict.count,(unsigned long long)classes,(unsigned long long)total,depth,now_s()-t0,m1.cpu-m0.cpu,maxrss_gb(),(unsigned long long)b.dict.ocount,(unsigned long long)(b.dict.nb*b.dict.stride),(unsigned long long)(b.dict.oslots*8));
    for(int i=0;i<=peak;i++)printf("%s%llu",i?",":"",(unsigned long long)raw[i]);
    printf("]");
    if(b.stop==1&&dmod)printf(",\"route\":\"%s\",\"route_msg\":\"%s\",\"route_length\":%zu,\"route_peak\":%d,\"route_s\":%.3f%s%s%s",rrc?"failed":"rebuilt",rmsg,rpath.n,rpk,REC_SECONDS,route&&!rrc?",\"route_file\":\"":"",route&&!rrc?route:"",route&&!rrc?"\"":"");
    if(dmod&&dmcheck)printf(",\"dmcheck\":\"%s\"",dmbad?"FAIL":"PASS");
    puts(",\"scope\":\"house graph at stated peak only; a hit is a fact only after the route is replayed by verifier_core; incomplete searches make no negative claim\"}");fflush(stdout);free(rpath.a);
    if(dump){FILE *f=fopen(dump,"w");if(!f)qfatal("dump open");qeach(&b.dict,print_house,f);if(fclose(f))qfatal("dump close");}
    ffree(&b.cur);qfree(&b.dict);free(b.tasks);
    for(int i=0;i<nth;i++){scratch_free(&ws[i].sc);ex_free(&ws[i].ex);}free(ws);return 0;
}
typedef struct{qdict *d;u64 *keys;size_t n;} qtestarg;
static void *qtest_worker(void *v){qtestarg *a=v;for(int pass=0;pass<3;pass++)for(size_t i=0;i<a->n;i++)qop(a->d,a->keys[i],1);return NULL;}
typedef struct{qdict *d;u64 n;unsigned char *seen;} qcheck;
static void check_key(u64 k,void *v){qcheck *c=v;u64 p=qperm(c->d,k);if((p>>32)!=7 || (u32)p>=c->n || c->seen[(u32)p]++)qfatal("selftest enumeration");}
static int selftest(void){
    u64 st=0x9e3779b97f4a7c15ULL;long tests=0;
    for(int bits=0;bits<=32;bits++){
        qdict d={.mask=bits==32?UINT64_MAX:(1ULL<<(bits+32))-1};
        for(int i=0;i<20000;i++){st=hmix(st+1);u64 k=st&d.mask;if(qunperm(&d,qperm(&d,k))!=k)qfatal("permutation inverse");tests++;}
    }
    for(int n=0;n<=MAXH;n++)for(int a=0;a<=n/2;a++){
        int b=n-a;u64 size=a?POW3[a-1]*NWT[b]:b?POW3[b-1]:1;
        for(int e=0;e<2;e++){u64 k=1+OFF[a][b]+(e?size-1:0);word x,y;int nx,ny;unpack2(k,&x,&nx,&y,&ny);if(nx!=a||ny!=b||pack2(x,nx,y,ny)!=k)qfatal("codec endpoints");tests++;}
    }
    for(int i=0;i<50000;i++){
        int n=i%(MAXW+1);word w=0;int prev=-1;
        for(int j=0;j<n;j++){int c;do{st=hmix(st+1);c=st&3;}while(prev>=0&&c==3-prev);w=(w<<2)|c;prev=c;}
        int m=n;word cyc=wcyc(w,&m);cw a[8],b[8];cm_all(cyc,m,a);cm_all_ref(cyc,m,b);
        for(int j=0;j<8;j++)if(cwcmp(a[j],b[j]))qfatal("canonical reference mismatch");
        if(winv(w,n)!=winv_ref(w,n)||wunrank(wrank(w,n),n)!=w)qfatal("long word rank/inverse");
        u64 key=canon_state(w,n,0,0);word x,y;int nx,ny;unpack2(key,&x,&nx,&y,&ny);if(canon_state(x,nx,y,ny)!=key)qfatal("canonical roundtrip");tests++;
    }
    qdict d;qinit(&d,12,31,12);u64 keys[1000];for(int i=0;i<1000;i++)keys[i]=qunperm(&d,(7ULL<<32)|(u64)i);
    pthread_t th[8];qtestarg arg={&d,keys,1000};for(int i=0;i<8;i++)if(pthread_create(&th[i],0,qtest_worker,&arg))qfatal("test thread");for(int i=0;i<8;i++)pthread_join(th[i],0);
    if(d.count!=1000||d.ocount!=969)qfatal("forced overflow count");
    for(int i=0;i<1000;i++)if(qop(&d,keys[i],0)!=0)qfatal("forced overflow lookup");
    for(int i=1000;i<2000;i++)if(qop(&d,qunperm(&d,(7ULL<<32)|(u64)i),0)!=-1)qfatal("absent lookup");
    unsigned char seen[1000]={0};qcheck c={&d,1000,seen};qeach(&d,check_key,&c);qfree(&d);
    printf("{\"selftest\":\"PASS\",\"codec_permutation_word_checks\":%ld,\"forced_bucket_keys\":1000,\"overflow\":969,\"threads\":8,\"zero_remainder\":true,\"keyspace38\":%llu}\n",tests,(unsigned long long)TOTOFF[39]);return 0;
}
static u64 number(const char *s){char *e;errno=0;u64 n=strtoull(s,&e,10);if(errno||!*s||*e||*s=='-')qfatal("invalid integer");return n;}
static int small_number(const char *s,u64 limit){u64 n=number(s);if(n>limit)qfatal("integer option outside range");return (int)n;}
static void usage14(void){fprintf(stderr,"ox14r --start W0 W1 --peak H [--threads N --bucket-bits B --bucket-cap 1|31|63 --overflow-lg L --dump FILE --levels FILE --cap N --split-min N --dm --dmcheck --route FILE --cid NAME --prefetch D --prefault]\nox14r --selftest | --overflow-fail-test | --canon-lines | --expand W0 W1 --peak H | --lit-test N H SEED [SPREAD]\n");exit(2);}
int main(int argc,char **argv){
    T0=now_s();init_maps();init_xmaps();init_rank();
    int peak=-1,nth=1,bits=-1,qcap=31,olg=-1,expand=0,dmod=0,dmcheck=0;u64 cap=UINT64_MAX,split_min=1ULL<<24;const char *a=NULL,*b=NULL,*dump=NULL,*levels=NULL,*route=NULL,*cid=NULL;
    for(int i=1;i<argc;i++){
        const char *o=argv[i];
#define ARG ((i+1<argc)?argv[++i]:(usage14(),""))
        if(!strcmp(o,"--selftest"))return selftest();
        else if(!strcmp(o,"--overflow-fail-test")){qdict d;qinit(&d,0,1,2);for(u64 k=1;k<=10;k++)qop(&d,k,1);qfatal("overflow test failed to abort");}
        else if(!strcmp(o,"--canon-lines")){char x[100],y[100];while(scanf("%99s %99s",x,y)==2){word u,v;int nu,nv;if(parse_word(x,&u,&nu)||parse_word(y,&v,&nv)||nu+nv>MAXH)qfatal("invalid canonical input");print_house(canon_state(u,nu,v,nv),stdout);}return 0;}
        else if(!strcmp(o,"--start")||!strcmp(o,"--expand")){expand=!strcmp(o,"--expand");a=ARG;b=ARG;}
        else if(!strcmp(o,"--peak"))peak=small_number(ARG,MAXH);
        else if(!strcmp(o,"--threads"))nth=small_number(ARG,256);
        else if(!strcmp(o,"--bucket-bits"))bits=small_number(ARG,32);
        else if(!strcmp(o,"--bucket-cap"))qcap=small_number(ARG,63);
        else if(!strcmp(o,"--overflow-lg"))olg=small_number(ARG,38);
        else if(!strcmp(o,"--cap"))cap=number(ARG);
        else if(!strcmp(o,"--split-min"))split_min=number(ARG);
        else if(!strcmp(o,"--dump"))dump=ARG;
        else if(!strcmp(o,"--levels"))levels=ARG;
        else if(!strcmp(o,"--dm"))dmod=1;
        else if(!strcmp(o,"--dmcheck"))dmcheck=1;
        else if(!strcmp(o,"--route"))route=ARG;
        else if(!strcmp(o,"--cid"))cid=ARG;
        else if(!strcmp(o,"--prefetch"))PFD=small_number(ARG,64);
        else if(!strcmp(o,"--prefault"))PREFAULT=1;
        else if(!strcmp(o,"--lit-test")){long n=(long)number(ARG);int h=small_number(ARG,MAXH);u64 seed=number(ARG);if(i+1<argc&&argv[i+1][0]!='-')LT_SPREAD=small_number(argv[++i],MAXH);if(LT_SPREAD<1)usage14();return lit_test(n,h,seed);}
        else usage14();
    }
    if(!a||!b||peak<4||peak>MAXH||nth<1||nth>256||cap<2||!split_min||(dmcheck&&!dmod)||(route&&!dmod))usage14();
    word x,y;int nx,ny;if(parse_word(a,&x,&nx)||parse_word(b,&y,&ny)||nx+ny>peak)qfatal("invalid start");
    if(expand){scratch sc;exctx ex={0};u64 raw[MAXH+1]={0};scratch_init(&sc);expand_full(&ex,canon_state(x,nx,y,ny),peak,&sc,raw);printf("{\"neighbours\":%zu,\"raw_by_len\":[",sc.out.n);for(int i=0;i<=peak;i++)printf("%s%llu",i?",":"",(unsigned long long)raw[i]);puts("]}");for(size_t i=0;i<sc.out.n;i++)print_house(sc.out.a[i],stdout);ex_free(&ex);scratch_free(&sc);return 0;}
    if(bits<0){bits=0;while(bits<32 && TOTOFF[peak+1]>((1ULL<<(bits+32))-1))bits++;}
    if(olg<0)olg=bits>4?bits:4;
    return search_run(x,nx,y,ny,peak,nth,bits,qcap,olg,cap,split_min,dump,levels,dmod,dmcheck,route,cid);
}
