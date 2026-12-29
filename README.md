> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# dense-hall-paige-core-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact density threshold `rho_p` (`2/3 < rho_p <= 3/4` for all `p >= 2`), sharp closed forms, charge-condition necessity, and the quasirandom `1/2`-sharpness obstruction (`Proposition Q:prop:sharp`) from **arXiv:2612.44549v1** (Wenxu Lu, Guanghui Wang, and Zhiwei Zhang, *"A dense Hall-Paige conjecture"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `2/6` public theorems use **zero axioms** and remaining `4/6` use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes unconditionally:

- `rho_small_primes`: exact values of `rho_p = 3k(k+1)/(2p(3k-p+1))` (`k = ceil(2(p-1)/3)`) at `p = 2, 3, 5, 7, 11, 13` (`3/4, 3/4, 18/25, 5/7, 84/121, 9/13`).
- `rho_strict_bounds_all_p`: for **all `p >= 2`**, `2/3 < rho_p <= 3/4`.
- `rho_closed_form_mod0_mod1`: exact simplification `rho_p = (2q + 1) / (3q + 1)` for `p = 3q` and `p = 3q + 1` (`q >= 1`).
- `charge_condition_necessary`: necessity of `sum(X) + sum(Y) = sum(Z)` for any matched triple over `Int`.
- `quasirandom_half_sharp`, `half_disjoint_feasible`: exact finite obstruction and feasibility for `Proposition Q:prop:sharp` (`n / 2 <= n - n / 2`).

It does **not** formalize the fractional-matching, coupling, or absorption proofs of Theorems `FM:thm:main` and `Q:thm:main`.

## Public Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `DenseHallPaigeCore.rho_small_primes` | none (`0` axioms) |
| `DenseHallPaigeCore.quasirandom_half_sharp` | none (`0` axioms) |
| `DenseHallPaigeCore.rho_strict_bounds_all_p` | `[propext, Classical.choice, Quot.sound]` |
| `DenseHallPaigeCore.rho_closed_form_mod0_mod1` | `[propext, Classical.choice, Quot.sound]` |
| `DenseHallPaigeCore.charge_condition_necessary` | `[propext, Classical.choice, Quot.sound]` |
| `DenseHallPaigeCore.half_disjoint_feasible` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false DenseHallPaigeCore.lean
shasum -a 256 -c SHA256SUMS.txt
```
