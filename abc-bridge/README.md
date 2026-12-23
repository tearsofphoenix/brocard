# abc-bridge: Brocard's equation from OpenAI's Lean `abc` theorem

This subproject connects two Lean developments:

* `pade-lean/PadeLean/OverholtAbc.lean` (this repository): Overholt's 1993 implication
  `PadeLean.ABC → Set.Finite {n | ∃ x, n ! + 1 = x ^ 2}`, with `abc` as an explicit `Prop`.
* OpenAI's `openai/math` repository, commit
  [`25d68c0`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean)
  (19 Dec 2026): Lean proofs of the classical `abc` conjecture
  (`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`) and of an effective `abc` inequality
  with an explicit multiplier (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`).

Composing them removes the hypothesis.

## Results (`BrocardABC/Unconditional.lean`)

| Lean name | Statement |
| :--- | :--- |
| `BrocardABC.strongABC_of_oai` | `PadeLean.StrongABC` (no hypotheses) |
| `BrocardABC.brocard_finite` | `Set.Finite {n \| ∃ x, n ! + 1 = x ^ 2}` |
| `BrocardABC.brocard_finite_int` | `Set.Finite {n : ℕ \| ∃ x : ℤ, (n ! : ℤ) + 1 = x ^ 2}` |
| `BrocardABC.brocard_factorial_le` | `4 ≤ n → n ! + 1 = x ^ 2 → n ! ≤ 4 * cutoff 1 ^ 2 * 256 ^ n` |
| `BrocardABC.brocard_le_explicit` | `n ! + 1 = x ^ 2 → n ≤ 4 * 2 ^ 2 ^ (2 ^ 9600000 * 3) + 4610` |

The explicit bound uses OpenAI's multiplier `cutoff 1 = 3 ^ H` with
`H = heightThreshold (1 / 3) = 2 ^ 2 ^ (2 ^ 9600000 * 3)`. Overholt's argument gives
`n ! ≤ 4 · 9^H · 256^n`, and `n ! ≥ 512^(n - 512)` then forces `n ≤ 4H + 4610`.
This is far above the range `n ≤ 10^15` already searched by Epstein and Glickman (2020),
so it does not determine the solution set `{4, 5, 7}`.

## What is trusted

* The statements above use only Mathlib notions (`Nat.factorial`, `Set.Finite`, powers).
  `rad_eq_radical` shows by `rfl` that OpenAI's `radical` is this repository's `rad`, and the
  bridge type-checks against OpenAI's theorems as they are stated, so no restatement is trusted.
* `#print axioms` for every theorem above, and for OpenAI's three theorems, reports only
  `propext`, `Classical.choice` and `Quot.sound` (`BrocardABC/Axioms.lean`).
* The 586 OpenAI files in the import closure (`oai-files.txt`) contain no `sorry`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by` or `extern`, and set no kernel-skipping option.
* The mathematics behind OpenAI's proofs is in the preprint *The abc conjecture*
  (11 December 2026), whose Lean scope page (`lean/docs/383.md`) covers both the classical and
  the effective statements. It had not been peer reviewed when this bridge was written. The Lean proofs are what is relied on here;
  an independent kernel replay (for example with `lean4checker`) has not been run in this repository.

## Build

Toolchain `leanprover/lean4:v4.34.1` and Mathlib `d13f23b`, the revisions pinned by
`openai/math`. These differ from `pade-lean` (Lean `v4.36.0`), so this is a separate Lake
project; it compiles `OverholtAbc.lean` from `../pade-lean` without copying it.

```bash
cd abc-bridge
./scripts/fetch-oai.sh      # sparse, shallow fetch of the 586 pinned files (about 50 MB)
lake exe cache get          # Mathlib d13f23b oleans
lake build                  # OpenAI's closure (~117k lines) and the bridge
lake env lean BrocardABC/Axioms.lean
```

OpenAI's files are under the Apache License 2.0 (`vendor/openai-math/LICENSE`); they are
fetched at build time and not redistributed in this repository.
