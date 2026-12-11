# pade-lean: targeted formalization of the new ingredients of Theorem 1.1

This is a separate Lean 4 + Mathlib project, independent of the zero-dependency `Brocard.lean`.
It covers only the two parts of the proof of Theorem 1.1 (`paper_draft.tex`, the N^{5/6} bound)
that are new compared with Bui–Pratt–Zaharescu (2023), and only where they can be proved
completely, without assuming any step of the argument.

| File | Paper | Statement |
|---|---|---|
| `PadeLean/WeightedSiegel.lean` | Lemma 3.2 (`lem:initial-pade`), L462–535 | `siegel_weighted_box`: pigeonhole Siegel lemma with a coordinate-dependent box |
| | | `siegel_weighted_box_pade`: specialisation with box `[0, X₀·Wᵏ]` and coefficients `≤ c·Rᵛ·W^(v−k)` |
| | L509–511 | `weighted_exponent_bound`: `S_𝒪 − (m/2)D(D+1) ≤ α ε₀ D² − (ε₀/2) D` |
| `PadeLean/SupportRestricted.lean` | proof of Prop. 2.2 from Prop. 2.4, L382–386 | `support_restricted_lower_bound`: some `\|∑ₛ P s j · p s\| ≥ 1/Z` |
| | L382–393 | `support_restricted_chain`: `1/Z ≤ m·x·B·ρ + x·E` for any support size `q ≥ 1` |

**Status: statements only.** Every proof is `sorry`. The statements are meant to be checked first
against the paper: is each hypothesis justified there, and does each conclusion say what the
paper needs? Proofs come once that check is done.

**Not formalized, on purpose:** Lemma 4.1 (monodromy / linear independence of the ωᵢ), Lemma 4.2
(dimension of the solution space of a linear ODE), the Nagata integrality of Lemma 5.1, and all
asymptotics in N. These remain paper proofs, and the manuscript should say so.

## Build

```bash
cd pade-lean
lake build
```

Lean `v4.36.0`, Mathlib tag `v4.36.0`. The imports are kept narrow, so that building Mathlib
from source compiles only what is needed when the prebuilt cache (`lake exe cache get`) is unavailable.
