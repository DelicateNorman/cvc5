# Checking a conflict between two word maps

Reproduction material for [cvc5#13379](https://github.com/cvc5/cvc5/issues/13379). The [solver change](https://github.com/DelicateNorman/cvc5/commit/a2fc11ed4e45735a7dd83c744c7a45371ff3bcc5) is the parent of the evidence commit. This directory is separate from the proposed patch. This work was AI-assisted.

## Example and counterexample

In [word10.smt2](word10.smt2), the input belongs to `(a|b|c)+`. The two maps agree on the counts of output symbols for `abc`, but can never produce the same word.

| Input | Left | Right |
|---|---|---|
| a | 01 | 100 |
| b | 00 | 0 |
| c | 10 | 01 |

Cancel the common prefix. Starting with a or c immediately gives a mismatch. Starting with b leaves one extra zero on the left. If there are k > 0 extra zeros, a causes a mismatch, b leaves k+1 zeros, and c either leaves a zero (k=1) or mismatches (k>1). Thus the single residual language `0+` suffices for every input length. See the [CPC derivation](word10.cpc) and [expert signature](../../proofs/eo/cpc/expert/rules/StringMaps.eo).

Changing the left image of c to 1 admits the witness [bc](wordctl-bc.smt2), since both outputs are 001. The inference must not fire. The check is incomplete: without the witness, neither build solved that query within one second.

## Local checks

Linux x86-64, unrestricted, mimalloc and poly disabled. Median wall times for three independent CLI processes per build on the same logical CPU, including startup. Timeout = all three attempts exceeded one second. The candidate added only `--strings-re-map-conflict`. These are selected examples.

| Input | [Main](https://github.com/cvc5/cvc5/commit/f7bdc650d8b87b854a6df84f0505e12109c5a085) | Candidate |
|---|---:|---:|
| [Issue example](13379-repro.smt2) | timeout | unsat, 12.00 ms |
| [Three letters](word10.smt2) | timeout | unsat, 22.79 ms |
| [Allow c](13379-control.smt2) | sat, 60.69 ms | sat, 61.27 ms |
| [Changed image, no witness](wordctl.smt2) | timeout | timeout |
| [Changed image, witness](wordctl-bc.smt2) | sat, 9.55 ms | sat, 10.27 ms |

From the checkout root:

```sh
./configure.sh unrestricted --ninja --auto-download --no-mimalloc --no-poly
ninja -C build cvc5-bin
build/bin/cvc5 --strings-re-map-conflict --check-proofs --proof-check=lazy --proof-pedantic=10 --check-proofs-complete --no-proof-allow-trust --proof-granularity=dsl-rewrite --dump-proofs contrib/re-map-check/word10.smt2
CVC5_REGRESSION_ARGS=--strings-re-map-conflict ctest --test-dir build -R '^regress0/(strings|seq|cores)/' --output-on-failure
```

The local regression run passed 380/380. The [incremental test](../../test/regress/cli/regress0/strings/re-map-incremental.smt2) checks a change of assumptions, a pop and a two-block witness. On 505 selected refutations (500 fixed-width PCP instances, one variable-width instance and four examples), the native proof check, Ethos with the new expert signature (including reference checks) and regenerated Logos accepted the certificates. Eight deliberately invalid variants were rejected by Ethos. This is a check of proof reconstruction on selected inputs, not a solve rate.

## Rule soundness

The [Lean theorem](Cpc/Proofs/Rules/Re_map_conflict.lean) has the generated statement for arbitrary models and proof states. See [runs of arbitrary length](Cpc/Proofs/RuleSupport/ReMapConflict.lean#L609), [closure](Cpc/Proofs/RuleSupport/ReMapConflict.lean#L709), and the [axiom and kernel replay log](replay.log). This establishes the CPC step, not the correctness of C++ search. Stock Logos does not yet know this rule.

Use Lean 4.36.0 on PATH. From this directory, with a fresh destination `case`:

```sh
git clone https://github.com/cvc5/logos.git logos-source
git -C logos-source checkout --detach 84912200716d4905103e5cd504c2f9322e164c0c
(cd logos-source && bash install/get-eo-compiler.sh)
python3 prepare.py logos-source case
(cd case/logos && bash scripts/cache-mathlib.sh)
(cd case/logos/verification && lake build Cpc.Proofs.Rules.Re_map_conflict)
python3 verify.py case/logos
(cd case/logos && lake build Cpc.Api)
(cd case/logos && lake env lean --run ../../Replay.lean ../../13379-repro.cpc ../../word10.cpc)
```

The staging script extends an isolated copy of the signature, checks the generated declaration before installing the proof and leaves the project's standard signature unchanged. The driver runs leanchecker in one process per module. [Logos copyright](LOGOS-COPYING) · [authors](LOGOS-AUTHORS).
