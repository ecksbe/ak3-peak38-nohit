# AK(3): no balanced-presentation route with total length at most 38

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24765626.svg)](https://doi.org/10.5281/zenodo.24765626)

**Status: computational result, not independently verified.** Not a formal (Lean) proof.

## Claim
For AK(3) = ⟨x, y | xyx = yxy, x³ = y⁴⟩, given as the relator pair `YXYxyx YYYYxxx` (capitals are inverses; ACC problem ac-00399),
an exhaustive breadth-first search over all presentations reachable by AC moves, where every
presentation on the way has total relator length at most 38, found **no route to the trivial presentation**.

| Field | Value |
|---|---|
| Result | nohit (search finished, frontier empty) |
| Classes visited | 234,422,248,588 (under the engine's quotient, see `src/quotient_r.h`) |
| Levels | 360 |
| Wall / CPU | 82,967 s (23.0 h) / 7,836,128 s |
| Peak memory | 1.40 TB |
| Run | 2026-10-25T23:31Z to 2026-10-26T22:3xZ, one 2 TB rented box |
| Engine | `ox15p`, sha256 `c4e0a60f9539ced61bbc5b03d5b6d4815a7996b4ccf8098ac9636eb71278e532` |

Raw records: `run/out.json`, `run/levels.tsv` (one row per level), `run/wd38b.log` (watchdog), `run/ak38b.sh` (exact command).

## Cross-check
At cap 28 the same engine counts 8,694,374 classes (`crosscheck/o12_28.out`). This equals the count
published independently in the SAIR ACC Proof Track entry P025. Caps 24 and 26 are included too.

## Known gaps (open)
1. Rebuild parity: a rebuild from source has not been shown to give a byte-identical binary.
2. Visited keys: the visited-key set was not stored, so it cannot be re-checked after the run.
3. Quotient = literal: the quotient was checked against a literal (no-quotient) search only up to length 17.
Any of these could in principle hide a missed route. No second engine has repeated the length-38 search.

## Cite
DOI: [10.5281/zenodo.24765626](https://doi.org/10.5281/zenodo.24765626) (all versions; v1.0 is [10.5281/zenodo.24765627](https://doi.org/10.5281/zenodo.24765627)).

## Authors
memcon.ai. The search engine, runs and this write-up were made by AI agents (Claude and GPT models) run by the team.

## Licence
Code: MIT. Data: CC BY 4.0.
