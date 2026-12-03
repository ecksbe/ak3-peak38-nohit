#!/bin/bash
# opusx AK38b = AK38 restarted on ox15p --prefault (P15p: the bucket array is written once per 2 MiB right after init, so it sits on transparent huge pages; fresh-w A/B at peak 30: -12.5% wall, level rows equal). (bargain-a2, AK lane, box-reserve --gate ak; chat 13:35Z go, the owner's standing unsolved-map RAM lane). AK(3) = ac-00399 "YXYxyx YYYYxxx" to peak 38
# on ox14r 34afb2cf (G1, G2, G4 PASS). Layout: bits 32, cap 63, overflow lg 33 (fails closed with rc 6 above 0.8 x 2^33 overflow entries, about 253G classes), --dm,
# and --route/--cid so a hit writes a route file for the verifier_core replay. No checkpoints: a stop means a restart from zero.
# Args: CPUS THREADS. The engine is started directly (setsid/nohup/taskset/nice all exec), so $! is the engine PID.
B=/root/akdeep/opusx/bt; G=$B/ak38b; X=$B/bin/ox15p; C=${1:?cpus}; T=${2:?threads}
[ -e $G ] && { echo "refuse: $G exists"; exit 1; }
mkdir -p $G; cd $G || exit 1
setsid nohup taskset -c $C nice -n 19 $X --start YXYxyx YYYYxxx --peak 38 --threads $T --bucket-bits 32 --bucket-cap 63 --overflow-lg 33 --dm --levels $G/levels.tsv --route $G/route.json --cid ac-00399 --prefault > $G/out.json 2> $G/err.txt < /dev/null &
P=$!; S=$(awk '{print $22}' /proc/$P/stat)
echo "$P $S $(date -u +%FT%TZ) $X $(sha256sum $X | cut -c1-16) cpus $C threads $T" | tee $G/engine.pid
