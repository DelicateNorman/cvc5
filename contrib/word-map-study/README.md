# Regular invariants for conflicting word maps

Research and reproduction material for [cvc5#13379](https://github.com/cvc5/cvc5/issues/13379). This directory is **outside** the proposed solver diff. The parent of this evidence commit is an unsigned preview of the solver tree at c53cff9f10ee7f16672f15c9e61f1256c5edc17e. Code and experiments were developed with AI assistance.

## What changes

For a nonempty concatenation of literal blocks, two chains of literal single-character replacements are homomorphisms. After cancelling the common output prefix, keep track of which side is ahead and by what word. A mismatch at a character is permanent. Two regular languages overapproximate the possible nonempty residuals. The invariant must cover all first blocks, exclude epsilon, and survive every possible next block.

For example, for a left residual and a block with images a,b, the long-residual check is: for **all** z, membership of bz implies membership of za. The certificate gives a relation closed under synchronous transitions from the pair of states reached by b and epsilon. Short residuals only need consideration when they are proper prefixes of b. Reversing all images is sound because the set of allowed block sequences is closed under reversal of block order. This is an incomplete search. Inconclusive cases fall through.

The implementation is opt-in, limited to unrestricted mode, finite literal unions (at most 16 blocks), at most 16 replacements per chain, 64 characters per block/intermediate image, and at most two output letters. The nontrivial search limits total image length to 128. Search uses the existing CaDiCaL dependency for small automata and a pattern-based fallback. The [C++ checker](../../src/theory/strings/word_map.cpp) rechecks the original block images, including for compressed proposals. The [CPC rule](../../proofs/eo/cpc/expert/rules/StringMaps.eo) checks the supplied invariant independently. Neither checker calls SAT.

## Measurements and limitations

Development experiments used cvc5 f7bdc65; the candidate was reapplied to 0be84aa. On this latter build the 381 strings, sequences and cores regressions passed. Across 500 generated incremental scripts, each returned unsat/sat/unsat/sat, with just the membership and equality in the first core. The 1,000 reference proofs and both formats for 19 codebook proofs matched the previous checked files byte for byte.

- [1,000 SMT-LIB 2025 QF_S files](results/pcp.csv) from Oliver Markgraf's 20250403-pcp-string family ([source](https://smt-lib.org/benchmarks.shtml), CC BY 4.0): 500 fixed-width and 500 variable-width PCP instances. All 1,000 had strict native checks, Ethos reference replay, and standalone replay using Logos regenerated with the extended signature. IDs in the CSV are local indices, not the numbers in the filenames. The family is one generator, not 1,000 independent applications.
- [32 fixed codebook tests](results/codebooks.csv) from [komm](https://github.com/rwnobrega/komm/blob/7040ebbfaadfb56101c5f6348952c127d2311a99/tests/lossless_coding/test_code_properties.py). These are **our SMT encoding**, not pre-existing SMT-LIB files. In a 10 s per-query comparison on the same formulas, stock f7bdc65 and the earlier #13403 version each decided 0, the earlier 820-line and current 700-line searchers each proved 19/20 uniquely decodable cases. The remaining one is the empty codebook. All 12 ambiguous cases remained unknown; [separately supplied witnesses](results/witnesses.csv) checked as sat. Of the 19, 12 are prefix codes for which the translation already rules out any initial ambiguity. The stronger examples are the seven non-prefix codes, e.g. [0, 01, 11](coding/c4.smt2). Comparing 0 with 01 leaves a 1. Extending the shorter side by 11 swaps the side holding that 1. The standard Sardinas–Patterson algorithm can handle this cycle directly.
- [Unmodified SMT files](results/public-files.csv): 1,274 source paths across SplitSMT, cvc5, OSTRICH, Sloth and Z3-Noodler, 1,264 distinct file hashes. Duplicate encodings remain, especially in SplitSMT. A separate diagnostic build added two one-time markers (before input extraction and on entering search). With and without the option, [the same answer sequences](results/public-pairs.csv) were observed: 281 completed, 779 with unknown and 204 parse or unsupported-feature errors. No candidate reached search under this budget. This is **not** evidence of general speedups on existing SMT problems. Flags: --incremental --produce-models --stats-all --tlimit-per=2500, 5 s process cap. The files were selected by syntax, not a random or blind sample.

[End-to-end ablations](results/ablation.csv) on f7bdc65 + this solver change, 3 s per query (532 inputs × 6 builds):

| Search enabled | Variable PCP /500 | Codebooks /32 |
|---|---:|---:|
| Full | 500 | 19 |
| No SAT proposals | 403 | 0 |
| No pattern search (including folding) | 474 | 19 |
| No adjacent-letter folding | 499 | 19 |
| Forward only | 493 | 15 |
| Skip the eight-state search | 500 | 16 |

These are budgeted experiments, not lower bounds on automata sizes. The codebook rows 4, 9 and 12 were lost without the eight-state search. The only loss without folding on the variable family was unsolved_pcp_instance_255.smt2. The ablations can be reproduced by disabling the corresponding branch of [search](../../src/theory/strings/word_map_search.cpp): nosat skips the encoder for n>1, nogap skips patterns, nofold disables the compressed call in patterns, fwd uses only back=false, and no8 omits n=8.

This study builds on existing work on regular invariants and SAT synthesis for PCP; see [Omori and Minamide](https://ceur-ws.org/Vol-3754/paper14.pdf) and [the proof archive](https://github.com/Mojashi/pcp-3-4-proofs). No new mathematical PCP results or competition scores are claimed.

## Reproduction

Run from this directory in the evidence checkout. The solver branch alone does not contain these supporting files.

```sh
(cd ../.. && ./configure.sh unrestricted --ninja --auto-download --no-mimalloc --no-poly)
ninja -C ../../build cvc5-bin
CVC5_REGRESSION_ARGS=--strings-re-map-conflict ctest --test-dir ../../build -R '^regress0/(strings|seq|cores)/' --output-on-failure
../../build/bin/cvc5 --strings-re-map-conflict --check-proofs --proof-check=lazy --proof-pedantic=10 --no-proof-allow-trust --check-proofs-complete --proof-granularity=dsl-rewrite --proof-print-reference --proof-print-conclusion --dump-proofs coding/c4.smt2
ethos --include=../../proofs/eo/cpc/Cpc.eo --include=../../proofs/eo/cpc/expert/CpcExpert.eo --reference=coding/c4.smt2 --require-proof-of-false codeproofs/ref/c4.cpc
```

Ethos revision 74756fb0c4a8be42e0867c4fb718c012172d5507. For Ethos remove the first two lines and final parenthesis of the dump. For Logos omit the reference and conclusion flags and use the standalone proofs.

If two finite messages collide, strip their shared message prefix. One of the first distinct codewords must prefix the other. A start tile records the difference; independent extensions of either side and a final separator realize a solution of the word-map equation. [Decoding.transfer](Decoding.lean) proves this implication. [The exporter](emit-codes.py) reads automata from the symmetric CPC step and recomputes the simulations. Each concrete Lean theorem verifies coverage of its codebook and the invariant via kernel reduction; see [audit](results/kernel-codebooks.txt). This does not verify the Python parser. Use Lean 4.36.0 on PATH.

```sh
curl -fsSL 'https://raw.githubusercontent.com/rwnobrega/komm/7040ebbfaadfb56101c5f6348952c127d2311a99/tests/lossless_coding/test_code_properties.py' -o komm-properties.py.txt
python3 encoding.py
LEAN_PATH=. lean -o Invariant.olean Invariant.lean
LEAN_PATH=. lean -o Decoding.olean Decoding.lean
python3 emit-codes.py
python3 check-codes.py
```

[Rule proof](Cpc/Proofs/Rules/Re_map_conflict.lean) for arbitrary models and proof states, [kernel replay](results/kernel-rule.txt). This extends a local copy of Logos, not the default signature. The theorem proves the soundness of the step, not the C++ implementation.

```sh
git clone https://github.com/cvc5/logos.git logos-source
git -C logos-source checkout --detach 84912200716d4905103e5cd504c2f9322e164c0c
(cd logos-source && bash install/get-eo-compiler.sh)
python3 prepare.py logos-source stage
(cd stage/logos && bash scripts/cache-mathlib.sh)
(cd stage/logos/verification && lake build Cpc.Proofs.Rules.Re_map_conflict)
python3 verify.py stage/logos
(cd stage/logos && lake build Cpc.Api)
(cd stage/logos && lake env lean --run ../../Replay.lean ../../codeproofs/plain/*.cpc)
```
