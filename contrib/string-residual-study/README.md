# Bounded residual conflicts for strings

This is an experimental branch for discussion of [cvc5#13379](https://github.com/cvc5/cvc5/issues/13379) and [#13378](https://github.com/cvc5/cvc5/issues/13378). It was developed with AI assistance. Nothing here is part of an upstream release.

**Review question:** Would a conflict inference over a positive language membership and a word equation fit the strings solver? The current prototype uses a preprocessing hook to exercise the idea; that placement, the separate change to strict core extraction, and the whole feature set are not proposed as a single patch for main.

## One example

In [word10.smt2](word10.smt2) the two replacement chains implement these maps:

| Letter | Left | Right |
|---|---|---|
| a | 01 | 100 |
| b | 00 | 0 |
| c | 10 | 01 |

The input is a nonempty sequence of letters. For `abc` the character counts of the two outputs agree, so character balances alone cannot refute the equation. Cancel common output prefixes after each letter. Starting with a or c gives a permanent mismatch. Starting with b leaves one extra zero on the left. If the left has k > 0 extra zeros:

- a gives a mismatch at the first position;
- b leaves k+1 zeros;
- c leaves one zero for k=1 and a mismatch for k>1.

The one-state invariant `0+` excludes equality for every nonempty input. [The CPC proof](word10.cpc) uses one step with the two assertions as premises. The guard recomputes the images and checks a cover; it does not trust a C++ search result. Changing just the left image of c to 1 admits [the witness bc](wordctl-bc.smt2), with both outputs equal to 001.

The C++ [search](../../src/theory/strings/residual.cpp) runs a bounded product of regular-language derivatives and string transformations. Inconclusive cases fall through to cvc5. The [expert CPC rules](../../proofs/eo/cpc/expert/rules/StringResidual.eo) recognize a narrower class of certificates. In particular, the residual rule has separate guards for word maps, containment and deletion. The periodic rule handles multiple commuting factors; it is not required for the example above.

## Small comparison

Both builds start from [f7bdc65](https://github.com/cvc5/cvc5/commit/f7bdc650d8b87b854a6df84f0505e12109c5a085), Linux x86-64, GCC 13.3, unrestricted, mimalloc and poly disabled. Median wall time of three independent CLI processes per input and build, pinned to the same logical CPU, including startup. The baseline used defaults, the prototype added only `--strings-residual`. Timeout means all three attempts exceeded the external one-second limit. These are selected examples, not evidence of a suite-wide speedup.

| Input | Main | Prototype |
|---|---:|---:|
| [Two maps](13379-repro.smt2) | timeout | unsat, 8.88 ms |
| [Three-letter maps](word10.smt2) | timeout | unsat, 8.87 ms |
| [Common period](13378-repro.smt2) | timeout | unsat, 8.89 ms |
| [Third letter possible](13379-control.smt2) | sat, 59.39 ms | sat, 60.04 ms |
| [Different periods](period-ba.smt2) | sat, 16.23 ms | sat, 15.27 ms |
| [Changed image, no witness supplied](wordctl.smt2) | timeout | timeout |
| [Changed image, witness supplied](wordctl-bc.smt2) | sat, 9.18 ms | sat, 9.31 ms |

The prototype was exercised on two selected public QF_S families. It refuted 450/450 negated predicates, 500/500 fixed-width PCP instances (all easy by a first-block argument), and only 1/500 variable-width PCP instances from pcp-3-4-hard. These families were inspected during development; they are not a blind test. The performance impact outside them needs measurement.

From the checkout root:

```sh
./configure.sh unrestricted --ninja --auto-download --no-mimalloc --no-poly
ninja -C build cvc5-bin
build/bin/cvc5 --strings-residual --check-proofs --proof-check=lazy --proof-pedantic=10 --check-proofs-complete --no-proof-allow-trust --proof-granularity=dsl-rewrite --dump-proofs contrib/string-residual-study/word10.smt2
CVC5_REGRESSION_ARGS=--strings-residual ctest --test-dir build -R '^regress0/(strings|seq|cores)/' --output-on-failure
```

The option is off by default; the precheck is skipped in safe mode. The local regression run passed 379/379 tests including [the scope test](../../test/regress/cli/regress0/strings/residual-incremental.smt2). This is not the full test suite.

## Proof obligations

For a local Logos build generated with the experimental signature, both step rules have general proofs: [residual](Cpc/Proofs/Rules/String_residual.lean) and [periodic](Cpc/Proofs/Rules/String_periodic.lean). For the example above, see [closure under arbitrary input sequences](Cpc/Proofs/RuleSupport/StringResidual/Closed.lean) and [unbounded runs of one symbol](Cpc/Proofs/RuleSupport/StringResidual/Runs.lean). [Audit.lean](Audit.lean) states the joint result with the original hypotheses; [replay log](replay.log).

These are soundness proofs for the step rules, not verification of C++ code or a claim that stock Logos already accepts the new signature. The expert signatures are added to a **separate** copy for proof checking. Local checks only; no upstream CI result.

With Lean 4.36.0 on PATH, run from this directory. Choose a fresh destination for `case`.

```sh
git clone https://github.com/cvc5/logos.git logos-source
git -C logos-source checkout --detach 84912200716d4905103e5cd504c2f9322e164c0c
(cd logos-source && bash install/get-eo-compiler.sh)
python3 prepare.py logos-source case
(cd case/logos && bash scripts/cache-mathlib.sh)
(cd case/logos/verification && lake build Cpc.Proofs.Rules.String_periodic Cpc.Proofs.Rules.String_residual)
python3 verify.py case/logos
```

The driver runs leanchecker in separate processes against imported dependencies. The calculus and verification outputs need a combined Lean search path. See [Logos copyright](LOGOS-COPYING) and [authors](LOGOS-AUTHORS).
