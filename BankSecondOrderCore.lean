/-
  BankSecondOrderCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact factorial
  strict convexity theorem, triple-derivative weight-collision exclusion,
  degree-2 four-derivative exclusion, and order-3 cancellation identity from
  arXiv:2612.44939v1 (Feng Lu and Junfeng Xu, "A second-order result on
  Bank's conjecture for the gamma function", Dec 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace BankSecondOrderCore

/-! ## Section 1: Exact factorial strict convexity `(j!)^(a+c) < (i!)^a * (k!)^c` -/

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Falling/rising factorial product `(n+1)*(n+2)*...*(n+m)`. -/
def ascProd (n : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => ascProd n m * (n + m + 1)

theorem fac_add_eq (n m : Nat) : fac (n + m) = fac n * ascProd n m := by
  induction m with
  | zero => simp [ascProd]
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega]
    simp only [fac, ascProd, ih]
    rw [Nat.mul_left_comm, Nat.mul_comm (n + m + 1) (ascProd n m)]

theorem ascProd_le_pow (n m : Nat) : ascProd n m ≤ (n + m) ^ m := by
  induction m with
  | zero => simp [ascProd]
  | succ m ih =>
    simp only [ascProd, Nat.pow_succ]
    have h1 : ascProd n m ≤ (n + m + 1) ^ m :=
      Nat.le_trans ih (Nat.pow_le_pow_left (by omega) m)
    exact Nat.mul_le_mul_right (n + m + 1) h1

theorem pow_le_ascProd (n m : Nat) : (n + 1) ^ m ≤ ascProd n m := by
  induction m with
  | zero => simp [ascProd]
  | succ m ih =>
    simp only [ascProd, Nat.pow_succ]
    exact Nat.mul_le_mul ih (by omega)

theorem pow_lt_pow_of_lt_pos {x y m : Nat} (hxy : x < y) (hm : 0 < m) : x ^ m < y ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hxy
    | succ m =>
      simp only [Nat.pow_succ]
      have h1 : x ^ (m + 1) < y ^ (m + 1) := ih (Nat.succ_pos m)
      exact Nat.mul_lt_mul_of_lt_of_lt h1 hxy

/-- Unconditional strict factorial convexity for ALL `i < j < k` with `j - i = c * g`,
    `k - j = a * g`, `a, c, g >= 1`:
    `(j!)^(a + c) < (i!)^a * (k!)^c`.
    Proved directly via rising factorials, with zero `log` and zero `Real`. -/
theorem factorial_strict_convexity (i g a c : Nat) (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) :
    let j := i + c * g
    let k := j + a * g
    (fac j) ^ (a + c) < (fac i) ^ a * (fac k) ^ c := by
  dsimp only
  let j := i + c * g
  let k := j + a * g
  have hj_eq : fac j = fac i * ascProd i (c * g) := fac_add_eq i (c * g)
  have hk_eq : fac k = fac j * ascProd j (a * g) := fac_add_eq j (a * g)
  have h_up : (ascProd i (c * g)) ^ a ≤ j ^ (a * c * g) := by
    have h1 : ascProd i (c * g) ≤ j ^ (c * g) := ascProd_le_pow i (c * g)
    have h2 : (ascProd i (c * g)) ^ a ≤ (j ^ (c * g)) ^ a := Nat.pow_le_pow_left h1 a
    rw [← Nat.pow_mul] at h2
    have heq : c * g * a = a * c * g := by
      rw [Nat.mul_right_comm, Nat.mul_comm c a]
    rwa [heq] at h2
  have h_dn : (j + 1) ^ (a * c * g) ≤ (ascProd j (a * g)) ^ c := by
    have h1 : (j + 1) ^ (a * g) ≤ ascProd j (a * g) := pow_le_ascProd j (a * g)
    have h2 : ((j + 1) ^ (a * g)) ^ c ≤ (ascProd j (a * g)) ^ c := Nat.pow_le_pow_left h1 c
    rw [← Nat.pow_mul] at h2
    have heq : a * g * c = a * c * g := by rw [Nat.mul_right_comm]
    rwa [heq] at h2
  have h_mid : j ^ (a * c * g) < (j + 1) ^ (a * c * g) :=
    pow_lt_pow_of_lt_pos (Nat.lt_succ_self j) (Nat.mul_pos (Nat.mul_pos ha hc) hg)
  have h_asc : (ascProd i (c * g)) ^ a < (ascProd j (a * g)) ^ c :=
    Nat.lt_of_le_of_lt h_up (Nat.lt_of_lt_of_le h_mid h_dn)
  have hpos : 0 < (fac i) ^ a * (fac j) ^ c :=
    Nat.mul_pos (Nat.pow_pos (fac_pos i)) (Nat.pow_pos (fac_pos j))
  have hmul : ((fac i) ^ a * (fac j) ^ c) * (ascProd i (c * g)) ^ a <
              ((fac i) ^ a * (fac j) ^ c) * (ascProd j (a * g)) ^ c :=
    Nat.mul_lt_mul_of_pos_left h_asc hpos
  have hL : ((fac i) ^ a * (fac j) ^ c) * (ascProd i (c * g)) ^ a = (fac j) ^ (a + c) := by
    rw [Nat.pow_add, Nat.mul_right_comm]
    congr 1
    rw [hj_eq, Nat.mul_pow]
  have hR : ((fac i) ^ a * (fac j) ^ c) * (ascProd j (a * g)) ^ c = (fac i) ^ a * (fac k) ^ c := by
    rw [hk_eq, Nat.mul_pow, Nat.mul_assoc]
  rwa [hL, hR] at hmul

/-! ## Section 2: `Corollary gaps` weight-difference & two-monomial exclusion -/

/-- Two exponent triples `(l1, m1, n1)` and `(l2, m2, n2)` of equal degree and weight
    for `(i, j, k)` satisfy `(j - i) * (l2 - l1) = (k - j) * (n2 - n1)` and
    `m2 - m1 = -(l2 - l1) - (n2 - n1)`. -/
theorem triple_weight_diff_structure (i j k l1 m1 n1 l2 m2 n2 : Int)
    (hdeg : l1 + m1 + n1 = l2 + m2 + n2)
    (hwt : i * l1 + j * m1 + k * n1 = i * l2 + j * m2 + k * n2) :
    (j - i) * (l2 - l1) = (k - j) * (n2 - n1) ∧
    m2 - m1 = -(l2 - l1) - (n2 - n1) := by
  constructor
  · have hm : m2 - m1 = -(l2 - l1) - (n2 - n1) := by omega
    have h1 : i * (l2 - l1) + j * (m2 - m1) + k * (n2 - n1) = 0 := by grind
    rw [hm] at h1
    grind
  · omega

/-- If `a1 + a2 = 0` and `a1 * D^t + a2 * N^t = 0` with `0 < D < N` and `t >= 1`,
    then `a1 = 0 ∧ a2 = 0`. -/
theorem two_monomial_excl (a1 a2 : Int) (D N t : Nat)
    (hDN : D < N) (ht : 0 < t)
    (hS0 : a1 + a2 = 0)
    (hS1 : a1 * ((D ^ t : Nat) : Int) + a2 * ((N ^ t : Nat) : Int) = 0) :
    a1 = 0 ∧ a2 = 0 := by
  have hpow : D ^ t < N ^ t := pow_lt_pow_of_lt_pos hDN ht
  have ha1 : a1 = -a2 := by omega
  rw [ha1] at hS1
  have hfac : a2 * (((N ^ t : Nat) : Int) - ((D ^ t : Nat) : Int)) = 0 := by grind
  have hpos : (0 : Int) < ((N ^ t : Nat) : Int) - ((D ^ t : Nat) : Int) := by omega
  have ha2 : a2 = 0 := by
    cases Int.mul_eq_zero.mp hfac with
    | inl h => exact h
    | inr h => omega
  exact ⟨by omega, ha2⟩

/-- Quadratic degree-2 four-derivative exclusion (`U_i U_j`, `0 <= i <= j <= 3`):
    the only repeated weights are `2, 3, 4`, with distinct factorial products
    `(2, 1)`, `(6, 2)`, and `(6, 4)`, forcing both coefficients to vanish. -/
theorem deg2_four_derivs_excluded (a1 a2 : Int) :
    (a1 + a2 = 0 ∧ a1 * (fac 0 * fac 2) + a2 * (fac 1 * fac 1) = 0 → a1 = 0 ∧ a2 = 0) ∧
    (a1 + a2 = 0 ∧ a1 * (fac 0 * fac 3) + a2 * (fac 1 * fac 2) = 0 → a1 = 0 ∧ a2 = 0) ∧
    (a1 + a2 = 0 ∧ a1 * (fac 1 * fac 3) + a2 * (fac 2 * fac 2) = 0 → a1 = 0 ∧ a2 = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro ⟨h1, h2⟩; dsimp only [fac] at h2; omega)

/-! ## Section 3: Order-3 cancellation identity and tightness witness -/

/-- Exact order-3 cancellation example `U_0^2 U_3 - 5 U_0 U_1 U_2 + 4 U_1^3`:
    - `S_0 = 1 - 5 + 4 = 0` and `S_1 = 0!0!3! - 5*0!1!2! + 4*(1!)^3 = 6 - 10 + 4 = 0`.
    - Substituting `G' = u*G`, `G'' = (u' + u^2)*G`, `G''' = (u'' + 3*u*u' + u^3)*G`
      gives `G^2 G''' - 5 G G' G'' + 4 (G')^3 = G^3 * (u'' - 2*u*u')`. -/
theorem order3_cancellation_identity (G u u1 u2 : Int) :
    let G1 := u * G
    let G2 := (u1 + u * u) * G
    let G3 := (u2 + 3 * u * u1 + u * u * u) * G
    (1 - 5 + 4 = (0 : Int)) ∧
    (fac 0 * fac 0 * fac 3 - 5 * (fac 0 * fac 1 * fac 2) + 4 * (fac 1 * fac 1 * fac 1) = (0 : Int)) ∧
    (G * G * G3 - 5 * G * G1 * G2 + 4 * G1 * G1 * G1 = G * G * G * (u2 - 2 * u * u1)) := by
  refine ⟨by decide, by decide, ?_⟩
  grind

/-- Sharpness witness for `Corollary gaps`: at degree `2b`, `(X - Y) * (X - rho * Y)`
    vanishes at both `U_ell = 1` (`X = Y = 1`) and `U_ell = ell!` (`X = rho * Y`). -/
theorem sharpness_degree_2b_both_vanish (Y rho : Int) :
    ((1 - 1) * (1 - rho * 1) = 0) ∧
    ((rho * Y - Y) * (rho * Y - rho * Y) = 0) := by
  constructor <;> grind

end BankSecondOrderCore
