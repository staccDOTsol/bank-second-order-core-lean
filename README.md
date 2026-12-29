> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# bank-second-order-core-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact factorial strict convexity theorem, triple-derivative weight-collision exclusion, degree-2 four-derivative exclusion, and order-3 cancellation identity from **arXiv:2612.44939v1** (Feng Lu and Junfeng Xu, *"A second-order result on Bank's conjecture for the gamma function"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `fac_pos` uses **zero axioms** and remaining `10/11` use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes the exact **combinatorial, factorial, and differential-algebraic identities over `Nat` and `Int`** from Corollary `gaps` and the order-3 cancellation section of arXiv:2612.44939v1:

- Section 1 (`factorial_strict_convexity`): unconditional, zero-`log` proof that `(j!)^(a + c) < (i!)^a * (k!)^c` for all `i < j < k` with `j - i = c * g`, `k - j = a * g`, `a, c, g >= 1`, proved directly via rising factorials (`ascProd`).
- Section 2 (`triple_weight_diff_structure`, `two_monomial_excl`, `deg2_four_derivs_excluded`): exact linear relation `(j - i)*(l2 - l1) = (k - j)*(n2 - n1)` for equal-degree equal-weight triples, two-monomial vanishing from `0 < D < N`, and quadratic degree-2 four-derivative exclusion over repeated weights `2, 3, 4`.
- Section 3 (`order3_cancellation_identity`, `sharpness_degree_2b_both_vanish`): verification that `U_0^2 U_3 - 5 U_0 U_1 U_2 + 4 U_1^3` satisfies `S_0 = 0` and `S_1 = 0` while reducing to `G^3 * (u'' - 2*u*u')`, and that `(X - Y)*(X - rho*Y)` vanishes at both evaluations at degree `2b`.

It does **not** formalize Nevanlinna theory, Clunie's lemma, meromorphic functions, or the analytic proof of Theorem `order2` / Theorem `main` over `Complex`.

## Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `BankSecondOrderCore.fac_pos` | none (`0` axioms) |
| `BankSecondOrderCore.fac_add_eq` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.ascProd_le_pow` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.pow_le_ascProd` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.pow_lt_pow_of_lt_pos` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.factorial_strict_convexity` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.triple_weight_diff_structure` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.two_monomial_excl` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.deg2_four_derivs_excluded` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.order3_cancellation_identity` | `[propext, Classical.choice, Quot.sound]` |
| `BankSecondOrderCore.sharpness_degree_2b_both_vanish` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false BankSecondOrderCore.lean
shasum -a 256 -c SHA256SUMS.txt
```
