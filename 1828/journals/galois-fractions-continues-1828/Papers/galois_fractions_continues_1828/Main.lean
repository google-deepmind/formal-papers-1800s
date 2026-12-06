/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

public section

namespace Papers.galois_fractions_continues_1828

open Polynomial

/-!
# Évariste Galois (1828): Démonstration d'un théorème sur les fractions continues périodiques

Formalization of Évariste Galois's 1828 paper in *Annales de Mathématiques* (Tome XIX, p. 294;
*Œuvres mathématiques*, Gauthier-Villars, 1897, pp. 1–8), covering:
1. Finite continued fractions, their 2×2 matrix representation, and Galois's reversal identity.
2. Purely periodic continued fractions (`periodicCF`), irrationality, and Gauss-map periodicity.
3. Galois's Main Theorem (Théorème) for equations of arbitrary degree (both `x > 1` and `0 < x <
1`).
4. Bounds on conjugate roots and Galois's Converse (reduced quadratic irrationals are purely
   periodic), including both Galois's pre-period elimination and the unconditional converse.
5. Symmetric (palindromic) periods and quadratic equations of the form `a x² - b x - a = 0`.
6. Galois's worked example `3 x² - 16 x + 18 = 0` and its transform `3 y² - 2 y - 3 = 0`.
-/

/-! ## Section 1: Finite continued fractions and 2×2 matrix representation -/

/-- A valid period for a simple continued fraction is a nonempty list of positive integers. -/
@[nolint defsWithUnderscore]
def IsValidPeriod (L : List ℕ) : Prop :=
  L ≠ [] ∧ ∀ a ∈ L, 1 ≤ a

/-- Characterization of `IsValidPeriod`. -/
lemma isValidPeriod_iff {L : List ℕ} :
    IsValidPeriod L ↔ L ≠ [] ∧ ∀ a ∈ L, 1 ≤ a := by
  rfl

/-- A valid period is nonempty. -/
lemma IsValidPeriod.ne_nil {L : List ℕ} (hL : IsValidPeriod L) : L ≠ [] := by
  exact hL.1

/-- Reversing a valid period yields a valid period. -/
lemma IsValidPeriod.reverse {L : List ℕ} (hL : IsValidPeriod L) : IsValidPeriod L.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr hL.1, fun a ha => hL.2 a (List.mem_reverse.mp ha)⟩

/-- Evaluate a finite continued fraction with partial quotients `L` and tail `t`:
`cfEval [a₀, ..., aₙ₋₁] t = a₀ + 1 / (a₁ + 1 / (... + 1 / (aₙ₋₁ + 1 / t)))`. -/
@[nolint defsWithUnderscore]
noncomputable def cfEval : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: l, t => (a : ℝ) + 1 / cfEval l t

/-- Base case of `cfEval` for the empty prefix. -/
@[simp]
lemma cfEval_nil (t : ℝ) : cfEval [] t = t := by rfl

/-- Recursive step of `cfEval` on a cons prefix. -/
@[simp]
lemma cfEval_cons (a : ℕ) (l : List ℕ) (t : ℝ) :
    cfEval (a :: l) t = (a : ℝ) + 1 / cfEval l t := by rfl

/-- Concatenation of continued fraction prefixes corresponds to composition of `cfEval`. -/
lemma cfEval_append (l₁ l₂ : List ℕ) (t : ℝ) :
    cfEval (l₁ ++ l₂) t = cfEval l₁ (cfEval l₂ t) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, cfEval, ih]

/-- For positive partial quotients and a positive tail, `cfEval` is positive. -/
lemma cfEval_pos {l : List ℕ} (hl : ∀ a ∈ l, 1 ≤ a) {t : ℝ} (ht : 0 < t) :
    0 < cfEval l t := by
  induction l with
  | nil => exact ht
  | cons a l ih =>
    simp only [cfEval]
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hl a (by simp)
    have hrec : 0 < cfEval l t := ih (fun b hb => hl b (by simp [hb]))
    positivity

/-- For a valid (nonempty, positive) list and a positive tail, `cfEval L t > 1`. -/
lemma cfEval_gt_one {L : List ℕ} (hL : IsValidPeriod L) {t : ℝ} (ht : 0 < t) :
    1 < cfEval L t := by
  cases L with
  | nil => exact absurd rfl hL.1
  | cons a l =>
    simp only [cfEval]
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hL.2 a (by simp)
    have hrec : 0 < cfEval l t := cfEval_pos (fun b hb => hL.2 b (by simp [hb])) ht
    have hinv : 0 < 1 / cfEval l t := one_div_pos.mpr hrec
    linarith

/-- Galois's step-by-step algebraic reversal identity (Galois 1828, proof of Théorème):
for any list of positive integers `l` and `x > 0`,
`cfEval l.reverse (-1 / cfEval l x) = -1 / x`. -/
lemma cfEval_reverse_neg_inv {l : List ℕ} (hl : ∀ a ∈ l, 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    cfEval l.reverse (-1 / cfEval l x) = -1 / x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl' : ∀ b ∈ l, 1 ≤ b := fun b hb => hl b (by simp [hb])
    rw [List.reverse_cons, cfEval_append]
    have hstep : cfEval [a] (-1 / cfEval (a :: l) x) = -1 / cfEval l x := by
      have hy : 0 < cfEval l x := cfEval_pos hl' hx
      have hz : 0 < cfEval (a :: l) x := cfEval_pos hl hx
      simp only [cfEval] at hz ⊢
      have hy_ne : cfEval l x ≠ 0 := ne_of_gt hy
      have hz_ne : (a : ℝ) + 1 / cfEval l x ≠ 0 := ne_of_gt hz
      field_simp
      ring
    rw [hstep]
    exact ih hl'

/-- 2×2 matrix over `ℕ` representing the Möbius transformation `t ↦ (p t + p') / (q t + q')`. -/
structure CFMat where
  /-- Top-left entry (numerator leading coefficient). -/
  p : ℕ
  /-- Top-right entry (numerator constant term). -/
  p' : ℕ
  /-- Bottom-left entry (denominator leading coefficient). -/
  q : ℕ
  /-- Bottom-right entry (denominator constant term). -/
  q' : ℕ

attribute [nolint defsWithUnderscore] CFMat.p CFMat.p' CFMat.q CFMat.q'

/-- Identity 2×2 matrix. -/
private def CFMat.one : CFMat := ⟨1, 0, 0, 1⟩

/-- Matrix multiplication for `CFMat`. -/
private def CFMat.mul (M N : CFMat) : CFMat :=
  ⟨M.p * N.p + M.p' * N.q, M.p * N.p' + M.p' * N.q',
   M.q * N.p + M.q' * N.q, M.q * N.p' + M.q' * N.q'⟩

/-- Matrix transpose for `CFMat`. -/
private def CFMat.transpose (M : CFMat) : CFMat :=
  ⟨M.p, M.q, M.p', M.q'⟩

/-- Elementary continued fraction matrix `[[a, 1], [1, 0]]`. -/
private def CFMat.ofNat (a : ℕ) : CFMat := ⟨a, 1, 1, 0⟩

/-- Product of elementary matrices for a list of partial quotients. -/
@[nolint defsWithUnderscore]
def cfMat : List ℕ → CFMat
  | [] => CFMat.one
  | a :: l => (CFMat.ofNat a).mul (cfMat l)

/-- Base case of `cfMat` for the empty list. -/
@[simp]
lemma cfMat_nil : cfMat [] = ⟨1, 0, 0, 1⟩ := by rfl

/-- Recursive step of `cfMat` on a cons list. -/
@[simp]
lemma cfMat_cons (a : ℕ) (l : List ℕ) :
    cfMat (a :: l) =
      ⟨a * (cfMat l).p + (cfMat l).q, a * (cfMat l).p' + (cfMat l).q',
       (cfMat l).p, (cfMat l).p'⟩ := by
  simp only [cfMat, CFMat.ofNat, CFMat.mul, one_mul, zero_mul, add_zero]

/-- Associativity of `CFMat.mul`. -/
private lemma CFMat.mul_assoc (A B C : CFMat) : (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  simp only [CFMat.mul, CFMat.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Right identity for `CFMat.mul`. -/
private lemma CFMat.mul_one (A : CFMat) : A.mul CFMat.one = A := by
  cases A
  simp [CFMat.mul, CFMat.one]

/-- Left identity for `CFMat.mul`. -/
private lemma CFMat.one_mul (A : CFMat) : CFMat.one.mul A = A := by
  cases A
  simp [CFMat.mul, CFMat.one]

/-- Transpose reverses multiplication order. -/
private lemma CFMat.transpose_mul (A B : CFMat) :
    (A.mul B).transpose = B.transpose.mul A.transpose := by
  cases A; cases B
  simp only [CFMat.mul, CFMat.transpose, CFMat.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- `cfMat` sends list concatenation to matrix multiplication. -/
private lemma cfMat_append (l₁ l₂ : List ℕ) : cfMat (l₁ ++ l₂) = (cfMat l₁).mul (cfMat l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, cfMat, CFMat.one_mul]
  | cons a l ih => simp only [List.cons_append, cfMat, ih, CFMat.mul_assoc]

/-- Reversing the list of partial quotients transposes its 2×2 matrix. -/
private lemma cfMat_reverse (l : List ℕ) : cfMat l.reverse = (cfMat l).transpose := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.reverse_cons, cfMat_append, cfMat, ih, CFMat.mul_one,
      CFMat.transpose_mul]
    rfl

/-- Determinant identity: `p * q' - p' * q = (-1) ^ l.length`. -/
lemma cfMat_det (l : List ℕ) :
    ((cfMat l).p : ℤ) * (cfMat l).q' - ((cfMat l).p' : ℤ) * (cfMat l).q =
      (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [cfMat, CFMat.one]
  | cons a l ih =>
    simp only [cfMat, CFMat.mul, CFMat.ofNat, List.length_cons, pow_succ]
    push_cast
    rw [← ih]
    ring

/-- Entry positivity and monotonicity bounds for `cfMat L` when `L` is a valid period. -/
lemma cfMat_bounds {L : List ℕ} (hL : IsValidPeriod L) :
    1 ≤ (cfMat L).p ∧ 1 ≤ (cfMat L).p' ∧ 1 ≤ (cfMat L).q ∧
    (cfMat L).q ≤ (cfMat L).p ∧ (cfMat L).q' ≤ (cfMat L).p' ∧
    (cfMat L).p' ≤ (cfMat L).p ∧ (cfMat L).q' < (cfMat L).p ∧
    (cfMat L).q + (cfMat L).q' < (cfMat L).p + (cfMat L).p' := by
  suffices h : 1 ≤ (cfMat L).p ∧ 1 ≤ (cfMat L).p' ∧ 1 ≤ (cfMat L).q ∧
      (cfMat L).q ≤ (cfMat L).p ∧ (cfMat L).q' ≤ (cfMat L).p' ∧
      (cfMat L).p' ≤ (cfMat L).p ∧ (cfMat L).q' < (cfMat L).p ∧
      (cfMat L).q + (cfMat L).q' < (cfMat L).p + (cfMat L).p' ∧
      (cfMat L).q' ≤ (cfMat L).q from
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  induction L with
  | nil => exact absurd rfl hL.1
  | cons a l ih =>
    have ha : 1 ≤ a := hL.2 a (by simp)
    cases l with
    | nil =>
      simp only [cfMat, CFMat.ofNat, CFMat.one, CFMat.mul]
      omega
    | cons b l' =>
      have hbl : IsValidPeriod (b :: l') :=
        ⟨List.cons_ne_nil b l', fun x hx => hL.2 x (by simp [hx])⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih hbl
      rw [show cfMat (a :: b :: l') = (CFMat.ofNat a).mul (cfMat (b :: l')) from rfl]
      simp only [CFMat.ofNat, CFMat.mul]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- For any list of positive integers `l` and `t > 0`, `cfEval l t` equals the Möbius action
of `cfMat l` on `t`. -/
lemma cfEval_eq_mobius {l : List ℕ} (hl : ∀ a ∈ l, 1 ≤ a) {t : ℝ} (ht : 0 < t) :
    cfEval l t = ((cfMat l).p * t + (cfMat l).p') / ((cfMat l).q * t + (cfMat l).q') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl' : ∀ b ∈ l, 1 ≤ b := fun b hb => hl b (by simp [hb])
    have hpos : 0 < cfEval l t := cfEval_pos hl' ht
    have hih := ih hl'
    rw [hih] at hpos
    have hnum : ((cfMat l).p : ℝ) * t + (cfMat l).p' ≠ 0 := by
      intro h; rw [h, zero_div] at hpos; exact lt_irrefl 0 hpos
    have hden : ((cfMat l).q : ℝ) * t + (cfMat l).q' ≠ 0 := by
      intro h; rw [h, div_zero] at hpos; exact lt_irrefl 0 hpos
    simp only [cfEval, hih, cfMat, CFMat.ofNat, CFMat.mul, Nat.cast_add, Nat.cast_mul,
      one_mul, zero_mul, add_zero]
    field_simp [hnum, hden]
    ring

/-! ## Section 2: Purely periodic continued fractions and irrationality -/

/-- The value of the purely periodic continued fraction `[overline{a₀, ..., aₙ₋₁}]`,
defined as the unique positive root of the associated quadratic equation
`q x² + (q' - p) x - p' = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def periodicCF (L : List ℕ) : ℝ :=
  let m := cfMat L
  (((m.p : ℝ) - m.q') + Real.sqrt (((m.p : ℝ) - m.q') ^ 2 + 4 * m.q * m.p')) / (2 * m.q)

/-- The rational quadratic polynomial `q X² + (q' - p) X - p'` associated to a period `L`. -/
private noncomputable def periodicQuad (L : List ℕ) : Polynomial ℚ :=
  let m := cfMat L
  C (m.q : ℚ) * X ^ 2 + C ((m.q' : ℚ) - m.p) * X - C (m.p' : ℚ)

/-- `periodicQuad L` has degree 2 whenever `L` is a valid period. -/
private lemma periodicQuad_natDegree {L : List ℕ} (hL : IsValidPeriod L) :
    (periodicQuad L).natDegree = 2 := by
  have hq : (cfMat L).q ≠ 0 := by
    have := (cfMat_bounds hL).2.2.1
    omega
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold periodicQuad
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  · unfold periodicQuad
    simp [hq]

/-- `periodicCF L` satisfies its defining quadratic equation. -/
lemma periodicCF_quad_eq_zero {L : List ℕ} (hL : IsValidPeriod L) :
    ((cfMat L).q : ℝ) * periodicCF L ^ 2 + (((cfMat L).q' : ℝ) - (cfMat L).p) * periodicCF L -
      (cfMat L).p' = 0 := by
  dsimp only [periodicCF]
  have hq : (0 : ℝ) < (cfMat L).q := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (cfMat_bounds hL).2.2.1
  have hdisc : 0 ≤ (((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p' := by
    positivity
  set s := Real.sqrt ((((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p')
  have hsq : s ^ 2 = (((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p' :=
    Real.sq_sqrt hdisc
  have hq_ne : ((cfMat L).q : ℝ) ≠ 0 := ne_of_gt hq
  field_simp [hq_ne]
  ring_nf
  rw [hsq]
  ring

/-- Every purely periodic continued fraction with positive partial quotients is strictly
greater than 1. -/
lemma periodicCF_gt_one {L : List ℕ} (hL : IsValidPeriod L) : 1 < periodicCF L := by
  dsimp only [periodicCF]
  obtain ⟨_, _, hq, _, _, _, _, hsum⟩ := cfMat_bounds hL
  have hq' : (0 : ℝ) < (cfMat L).q := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hsum' : ((cfMat L).q : ℝ) + (cfMat L).q' < (cfMat L).p + (cfMat L).p' := by
    exact_mod_cast hsum
  rw [lt_div_iff₀ (by linarith)]
  have hlt : 2 * ((cfMat L).q : ℝ) - (((cfMat L).p : ℝ) - (cfMat L).q') <
      Real.sqrt ((((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p') := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  linarith

/-- `periodicCF L` is a fixed point of `cfEval L`. -/
lemma periodicCF_fixed_point {L : List ℕ} (hL : IsValidPeriod L) :
    cfEval L (periodicCF L) = periodicCF L := by
  have hx : 0 < periodicCF L := lt_trans zero_lt_one (periodicCF_gt_one hL)
  rw [cfEval_eq_mobius hL.2 hx]
  have hq : (0 : ℝ) < (cfMat L).q := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (cfMat_bounds hL).2.2.1
  have hden : ((cfMat L).q : ℝ) * periodicCF L + (cfMat L).q' ≠ 0 := ne_of_gt (by positivity)
  rw [div_eq_iff hden]
  have hquad := periodicCF_quad_eq_zero hL
  linear_combination -hquad

/-- `periodicCF L` is the unique positive fixed point of `cfEval L`. -/
lemma periodicCF_unique {L : List ℕ} (hL : IsValidPeriod L) {x : ℝ}
    (hx : 0 < x) (hfix : cfEval L x = x) : x = periodicCF L := by
  have hmob := cfEval_eq_mobius hL.2 hx
  rw [hfix] at hmob
  have hq : (0 : ℝ) < (cfMat L).q := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (cfMat_bounds hL).2.2.1
  have hp' : (0 : ℝ) < (cfMat L).p' := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (cfMat_bounds hL).2.1
  have hden : (0 : ℝ) < (cfMat L).q * x + (cfMat L).q' := by positivity
  have hquad_x : ((cfMat L).q : ℝ) * x ^ 2 + (((cfMat L).q' : ℝ) - (cfMat L).p) * x -
      (cfMat L).p' = 0 := by
    have h1 : x * (((cfMat L).q : ℝ) * x + (cfMat L).q') = ((cfMat L).p : ℝ) * x + (cfMat L).p' :=
      (eq_div_iff (ne_of_gt hden)).mp hmob
    linear_combination h1
  have hquad_y := periodicCF_quad_eq_zero hL
  have hy : 0 < periodicCF L := lt_trans zero_lt_one (periodicCF_gt_one hL)
  have hprod : (x - periodicCF L) * (((cfMat L).q : ℝ) * x * periodicCF L + (cfMat L).p') = 0 := by
    linear_combination periodicCF L * hquad_x - x * hquad_y
  have hpos : (0 : ℝ) < ((cfMat L).q : ℝ) * x * periodicCF L + (cfMat L).p' := by positivity
  rcases mul_eq_zero.mp hprod with hsub | hzero
  · linarith
  · linarith

/-- Helper for irrationality: `m² + 4` is never a perfect square for `m ≥ 1`. -/
lemma sq_add_four_ne_sq {m k : ℤ} (hm : 1 ≤ m) : m ^ 2 + 4 ≠ k ^ 2 := by
  intro h
  have h1 : |k| ^ 2 = m ^ 2 + 4 := by rw [sq_abs, h]
  have h2 : 0 ≤ |k| := abs_nonneg k
  rcases lt_trichotomy |k| (m + 1) with hlt | heq | hgt
  · have : |k| ≤ m := by omega
    nlinarith
  · rw [heq] at h1
    ring_nf at h1
    omega
  · have : m + 2 ≤ |k| := by omega
    nlinarith

/-- Helper for irrationality: `m² - 4` is never a perfect square for `m ≥ 3`. -/
lemma sq_sub_four_ne_sq {m k : ℤ} (hm : 3 ≤ m) : m ^ 2 - 4 ≠ k ^ 2 := by
  intro h
  rcases le_total 0 k with hk0 | hk0
  · rcases (by omega : k ≤ m - 1 ∨ m ≤ k) with h1 | h1 <;> nlinarith
  · rcases (by omega : -k ≤ m - 1 ∨ m ≤ -k) with h1 | h1 <;> nlinarith

/-- The integer discriminant `(p - q')² + 4 q p'` of `periodicQuad L` is not a perfect square. -/
lemma periodicCF_disc_not_sq {L : List ℕ} (hL : IsValidPeriod L) :
    ¬ ∃ k : ℤ, (((cfMat L).p : ℤ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p' = k ^ 2 := by
  rintro ⟨k, hk⟩
  have hdet := cfMat_det L
  rcases Nat.even_or_odd L.length with heven | hodd
  · rw [heven.neg_one_pow] at hdet
    have hge3 : (3 : ℤ) ≤ (cfMat L).p + (cfMat L).q' := by
      cases L with
      | nil => exact absurd rfl hL.1
      | cons a l =>
        cases l with
        | nil => simp at heven
        | cons b l' =>
          have ha : 1 ≤ a := hL.2 a (by simp)
          have hbl : IsValidPeriod (b :: l') :=
            ⟨List.cons_ne_nil b l', fun x hx => hL.2 x (by simp [hx])⟩
          have hb := cfMat_bounds hbl
          rw [show cfMat (a :: b :: l') = (CFMat.ofNat a).mul (cfMat (b :: l')) from rfl]
          simp only [CFMat.ofNat, CFMat.mul]
          have : 3 ≤ a * (cfMat (b :: l')).p + 1 * (cfMat (b :: l')).q + (cfMat (b :: l')).p' := by
            nlinarith [hb.1, hb.2.1, hb.2.2.1]
          omega
    have heq : (((cfMat L).p : ℤ) + (cfMat L).q') ^ 2 - 4 = k ^ 2 := by
      linear_combination hk + 4 * hdet
    exact sq_sub_four_ne_sq hge3 heq
  · rw [hodd.neg_one_pow] at hdet
    have hge1 : (1 : ℤ) ≤ (cfMat L).p + (cfMat L).q' := by
      have hp := (cfMat_bounds hL).1
      omega
    have heq : (((cfMat L).p : ℤ) + (cfMat L).q') ^ 2 + 4 = k ^ 2 := by
      linear_combination hk + 4 * hdet
    exact sq_add_four_ne_sq hge1 heq

/-- Every purely periodic continued fraction is irrational. -/
theorem periodicCF_irrational (L : List ℕ) (hL : IsValidPeriod L) :
    Irrational (periodicCF L) := by
  rintro ⟨r, hr⟩
  apply periodicCF_disc_not_sq hL
  have hq : (0 : ℝ) < (cfMat L).q := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (cfMat_bounds hL).2.2.1
  have hdisc : 0 ≤ (((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p' := by
    positivity
  dsimp only [periodicCF] at hr
  have hsqrt : Real.sqrt ((((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p') =
      2 * (cfMat L).q * r - ((cfMat L).p - (cfMat L).q') := by
    have h1 : (r : ℝ) * (2 * (cfMat L).q) = ((cfMat L).p - (cfMat L).q') +
        Real.sqrt ((((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p') := by
      rw [hr, div_mul_cancel₀ _ (by positivity)]
    linarith
  set s : ℚ := 2 * (cfMat L).q * r - ((cfMat L).p - (cfMat L).q')
  have hs_eq : (s : ℝ) =
      Real.sqrt ((((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p') := by
    rw [hsqrt]
    simp [s]
  have hs_sq : (s : ℝ) ^ 2 =
      (((cfMat L).p : ℝ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p' := by
    rw [hs_eq, Real.sq_sqrt hdisc]
  set D : ℤ := (((cfMat L).p : ℤ) - (cfMat L).q') ^ 2 + 4 * (cfMat L).q * (cfMat L).p'
  have hDq : (D : ℚ) = s ^ 2 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast [D]
    linarith [hs_sq]
  have hden_ne : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hnum_sq : (D : ℚ) * (s.den : ℚ) ^ 2 = (s.num : ℚ) ^ 2 := by
    have hs_mul : s * (s.den : ℚ) = (s.num : ℚ) := by
      calc s * (s.den : ℚ) = ((s.num : ℚ) / (s.den : ℚ)) * (s.den : ℚ) := by
            rw [Rat.num_div_den s]
        _ = (s.num : ℚ) := div_mul_cancel₀ _ hden_ne
    rw [hDq, ← mul_pow, hs_mul]
  have hD_int : D * (s.den : ℤ) ^ 2 = s.num ^ 2 := by
    exact_mod_cast hnum_sq
  have hdvd_int : (s.den : ℤ) ∣ s.num ^ 2 := ⟨D * s.den, by linarith⟩
  have hdvd_nat : s.den ∣ s.num.natAbs ^ 2 := by
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd.mp hdvd_int
  have hcop : Nat.Coprime s.den (s.num.natAbs ^ 2) := s.reduced.symm.pow_right 2
  have hdvd1 : s.den ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd_nat
  have hden1 : s.den = 1 := Nat.eq_one_of_dvd_one hdvd1
  refine ⟨s.num, ?_⟩
  rw [hden1] at hD_int
  simpa [D] using hD_int

/-- `-1 / periodicCF L.reverse` satisfies the same quadratic equation `periodicQuad L`. -/
lemma periodicCF_neg_inv_reverse_quad_eq_zero {L : List ℕ} (hL : IsValidPeriod L) :
    ((cfMat L).q : ℝ) * (-1 / periodicCF L.reverse) ^ 2 +
      (((cfMat L).q' : ℝ) - (cfMat L).p) * (-1 / periodicCF L.reverse) - (cfMat L).p' = 0 := by
  have hrev : IsValidPeriod L.reverse := hL.reverse
  have hy_gt : 1 < periodicCF L.reverse := periodicCF_gt_one hrev
  have hy_ne : periodicCF L.reverse ≠ 0 := by linarith
  have hquad := periodicCF_quad_eq_zero hrev
  simp only [cfMat_reverse, CFMat.transpose] at hquad
  field_simp [hy_ne]
  linear_combination -hquad

/-- `periodicCF L` is a root of `periodicQuad L`. -/
private lemma periodicCF_aeval_periodicQuad {L : List ℕ} (hL : IsValidPeriod L) :
    Polynomial.aeval (periodicCF L) (periodicQuad L) = 0 := by
  simp only [periodicQuad, map_sub, map_add, map_mul, map_pow, aeval_X, map_natCast]
  exact periodicCF_quad_eq_zero hL

/-- `-1 / periodicCF L.reverse` is a root of `periodicQuad L`. -/
private lemma periodicCF_neg_inv_reverse_aeval {L : List ℕ} (hL : IsValidPeriod L) :
    Polynomial.aeval (-1 / periodicCF L.reverse) (periodicQuad L) = 0 := by
  simpa [periodicQuad] using periodicCF_neg_inv_reverse_quad_eq_zero hL

/-- Any rational polynomial vanishing at an irrational root of a degree-2 rational polynomial `Q`
is divisible by `Q`. -/
private lemma quad_dvd_of_irrational_root {Q P : Polynomial ℚ} (hdeg : Q.natDegree = 2) {x : ℝ}
    (hx : Irrational x) (hQ : Polynomial.aeval x Q = 0) (hP : Polynomial.aeval x P = 0) :
    Q ∣ P := by
  rw [← EuclideanDomain.mod_eq_zero]
  by_contra hmod
  have hQ0 : Q ≠ 0 := by
    intro h
    simp [h] at hdeg
  set R := P % Q
  have hR : aeval x R = 0 := by
    have h := congrArg (aeval x) (EuclideanDomain.div_add_mod P Q)
    simp only [map_add, map_mul, hQ, hP, zero_mul, zero_add] at h
    exact h
  have hlt : R.natDegree < 2 := by
    have h := Polynomial.degree_mod_lt P hQ0
    rw [Polynomial.degree_eq_natDegree hmod, Polynomial.degree_eq_natDegree hQ0, hdeg] at h
    exact_mod_cast h
  have hR_eq : R = C (R.coeff 1) * X + C (R.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      have h0 : R.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  rw [hR_eq] at hR
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast] at hR
  by_cases h1 : R.coeff 1 = 0
  · rw [h1] at hR hR_eq
    simp only [Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at hR
    rw [hR] at hR_eq
    simp only [map_zero, zero_mul, add_zero] at hR_eq
    exact hmod hR_eq
  · apply hx
    refine ⟨-(R.coeff 0) / R.coeff 1, ?_⟩
    have h1' : (R.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp [h1']
    linarith

/-! ## Section 3: Gauss map and continued fraction expansion of `periodicCF` -/

/-- One step of the Gauss map `x ↦ 1 / (x - ⌊x⌋)` for simple continued fraction expansion. -/
private noncomputable def gaussStep (x : ℝ) : ℝ := 1 / (x - ⌊x⌋)

/-- Cyclic left shift of a list by one position. -/
private def rotate1 : List ℕ → List ℕ
  | [] => []
  | a :: l => l ++ [a]

/-- `rotate1` preserves validity of a period. -/
private lemma isValidPeriod_rotate1 {L : List ℕ} (hL : IsValidPeriod L) :
    IsValidPeriod (rotate1 L) := by
  cases L with
  | nil => exact absurd rfl hL.1
  | cons a l =>
    refine ⟨by simp [rotate1], fun b hb => ?_⟩
    simp only [rotate1, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hL.2 b (by simp [hb])
    · exact hL.2 b (by simp)

/-- `rotate1` preserves list length. -/
private lemma rotate1_length (L : List ℕ) : (rotate1 L).length = L.length := by
  cases L with
  | nil => rfl
  | cons a l => simp [rotate1]

/-- The integer part (first partial quotient) of `periodicCF (a :: l)` is `a`. -/
lemma periodicCF_floor {a : ℕ} {l : List ℕ} (hL : IsValidPeriod (a :: l)) :
    ⌊periodicCF (a :: l)⌋ = (a : ℤ) := by
  have hfix := periodicCF_fixed_point hL
  simp only [cfEval] at hfix
  have hx : 1 < periodicCF (a :: l) := periodicCF_gt_one hL
  have htail : 1 < cfEval l (periodicCF (a :: l)) := by
    cases l with
    | nil => exact hx
    | cons b l' =>
      exact cfEval_gt_one ⟨List.cons_ne_nil b l', fun c hc => hL.2 c (by simp [hc])⟩ (by linarith)
  have hpos : 0 < 1 / cfEval l (periodicCF (a :: l)) := one_div_pos.mpr (by linarith)
  have hlt : 1 / cfEval l (periodicCF (a :: l)) < 1 := (div_lt_one (by linarith)).mpr htail
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- Applying the Gauss map to `periodicCF (a :: l)` shifts the period cyclically to `l ++ [a]`. -/
private lemma periodicCF_gaussStep {a : ℕ} {l : List ℕ} (hL : IsValidPeriod (a :: l)) :
    gaussStep (periodicCF (a :: l)) = periodicCF (l ++ [a]) := by
  set x := periodicCF (a :: l)
  have hx_pos : 0 < x := by linarith [periodicCF_gt_one hL]
  have hfix : (a : ℝ) + 1 / cfEval l x = x := periodicCF_fixed_point hL
  have hfloor : ⌊x⌋ = (a : ℤ) := periodicCF_floor hL
  have hgauss : gaussStep x = cfEval l x := by
    simp only [gaussStep, hfloor, Int.cast_natCast]
    have hsub : x - (a : ℝ) = 1 / cfEval l x := by linarith
    rw [hsub, one_div_one_div]
  rw [hgauss]
  have hy_pos : 0 < cfEval l x := cfEval_pos (fun b hb => hL.2 b (by simp [hb])) hx_pos
  have hy_fix : cfEval (l ++ [a]) (cfEval l x) = cfEval l x := by
    rw [cfEval_append]
    simp only [cfEval, hfix]
  exact periodicCF_unique (isValidPeriod_rotate1 hL) hy_pos hy_fix

/-- Iterating the Gauss map `k` times rotates the period by `k` steps. -/
private lemma periodicCF_gaussStep_iterate {L : List ℕ} (hL : IsValidPeriod L) (k : ℕ) :
    gaussStep^[k] (periodicCF L) = periodicCF (rotate1^[k] L) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    cases L with
    | nil => exact absurd rfl hL.1
    | cons a l =>
      rw [periodicCF_gaussStep hL]
      exact ih (isValidPeriod_rotate1 hL)

private lemma isValidPeriod_rotate1_iterate {L : List ℕ} (hL : IsValidPeriod L) (k : ℕ) :
    IsValidPeriod (rotate1^[k] L) := by
  induction k with
  | zero => exact hL
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isValidPeriod_rotate1 ih

/-- Two valid periods of the same length defining the same `periodicCF` must be equal. -/
lemma periodicCF_eq_of_length_eq {L₁ L₂ : List ℕ} (hL₁ : IsValidPeriod L₁)
    (hL₂ : IsValidPeriod L₂) (hlen : L₁.length = L₂.length)
    (heq : periodicCF L₁ = periodicCF L₂) : L₁ = L₂ := by
  have hrot : ∀ (L : List ℕ) (k : ℕ), k ≤ L.length → rotate1^[k] L = L.drop k ++ L.take k := by
    intro L k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      have hlt : k < L.length := hk
      rw [List.drop_eq_getElem_cons hlt, List.cons_append, rotate1, List.append_assoc,
        List.take_add_one, List.getElem?_eq_getElem hlt]
      rfl
  refine List.ext_getElem hlen fun k hk₁ hk₂ => ?_
  have hiter : periodicCF (rotate1^[k] L₁) = periodicCF (rotate1^[k] L₂) := by
    rw [← periodicCF_gaussStep_iterate hL₁ k, ← periodicCF_gaussStep_iterate hL₂ k, heq]
  have h1 : rotate1^[k] L₁ = L₁[k] :: (L₁.drop (k + 1) ++ L₁.take k) := by
    rw [hrot L₁ k (Nat.le_of_lt hk₁), List.drop_eq_getElem_cons hk₁, List.cons_append]
  have h2 : rotate1^[k] L₂ = L₂[k] :: (L₂.drop (k + 1) ++ L₂.take k) := by
    rw [hrot L₂ k (Nat.le_of_lt hk₂), List.drop_eq_getElem_cons hk₂, List.cons_append]
  have hv1 := isValidPeriod_rotate1_iterate hL₁ k
  have hv2 := isValidPeriod_rotate1_iterate hL₂ k
  rw [h1] at hv1 hiter
  rw [h2] at hv2 hiter
  have hfl := congrArg (fun x : ℝ => ⌊x⌋) hiter
  rw [periodicCF_floor hv1, periodicCF_floor hv2] at hfl
  exact_mod_cast hfl

private lemma rotate1_length_iterate (L : List ℕ) (k : ℕ) :
    (rotate1^[k] L).length = L.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rotate1_length, ih]

private lemma rotate1_getElem {L : List ℕ} (hL : L ≠ []) {i : ℕ} (hi : i < L.length) :
    (rotate1 L)[i]'(by rw [rotate1_length]; exact hi) =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a l =>
    simp only [rotate1, List.length_cons] at hi ⊢
    by_cases hlt : i < l.length
    · simp [List.getElem_append_left hlt, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]
    · have heq : i = l.length := by omega
      subst heq
      simp [List.getElem_append_right (le_refl _)]

private lemma rotate1_iterate_getElem_zero {L : List ℕ} (hL : L ≠ []) (k : ℕ) :
    (rotate1^[k] L)[0]'(by
      rw [rotate1_length_iterate]
      exact List.length_pos_of_ne_nil hL) =
      L[k % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL)) := by
  have hgen : ∀ (k i : ℕ) (hi : i < L.length),
      (rotate1^[k] L)[i]'(by rw [rotate1_length_iterate]; exact hi) =
        L[(i + k) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL)) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      have hlen : (rotate1^[k] L).length = L.length := rotate1_length_iterate L k
      have hne : rotate1^[k] L ≠ [] := by
        intro h
        rw [h] at hlen
        exact (List.length_pos_of_ne_nil hL).ne' hlen.symm
      have hi' : i < (rotate1^[k] L).length := by rw [hlen]; exact hi
      have hstep : (rotate1^[k + 1] L)[i]'(by rw [rotate1_length_iterate]; exact hi) =
          (rotate1 (rotate1^[k] L))[i]'(by rw [rotate1_length, hlen]; exact hi) := by
        simp only [Function.iterate_succ_apply']
      rw [hstep, rotate1_getElem hne hi']
      have hmod_lt : (i + 1) % (rotate1^[k] L).length < L.length := by
        rw [hlen]
        exact Nat.mod_lt _ (List.length_pos_of_ne_nil hL)
      have hih := ih ((i + 1) % (rotate1^[k] L).length) hmod_lt
      have hidx :
          ((i + 1) % (rotate1^[k] L).length + k) % L.length = (i + (k + 1)) % L.length := by
        rw [hlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        ring
      have hLpos := List.length_pos_of_ne_nil hL
      have hne_pos := List.length_pos_of_ne_nil hne
      calc
        (rotate1^[k] L)[(i + 1) % (rotate1^[k] L).length]'(Nat.mod_lt _ hne_pos) =
            L[((i + 1) % (rotate1^[k] L).length + k) % L.length]'(Nat.mod_lt _ hLpos) := hih
        _ = L[(i + (k + 1)) % L.length]'(Nat.mod_lt _ hLpos) := by simp only [hidx]
  simpa using hgen k 0 (List.length_pos_of_ne_nil hL)

private lemma periodicCF_fract_ne_zero {L : List ℕ} (hL : IsValidPeriod L) :
    Int.fract (periodicCF L) ≠ 0 := by
  intro h
  apply periodicCF_irrational L hL
  refine ⟨⌊periodicCF L⌋, ?_⟩
  rw [Int.fract] at h
  exact_mod_cast (sub_eq_zero.mp h).symm

private lemma periodicCF_inv_fract {L : List ℕ} (hL : IsValidPeriod L) :
    (Int.fract (periodicCF L))⁻¹ = periodicCF (rotate1 L) := by
  cases L with
  | nil => exact absurd rfl hL.1
  | cons a l =>
    rw [Int.fract, ← one_div]
    exact periodicCF_gaussStep hL

/-- The integer head term of Mathlib's canonical continued fraction `GenContFract.of (periodicCF L)`
is the first partial quotient `L[0]`. -/
public theorem periodicCF_gcf_h (L : List ℕ) (hL : IsValidPeriod L) :
    (GenContFract.of (periodicCF L)).h =
      ((L[0]'(List.length_pos_of_ne_nil hL.ne_nil) : ℤ) : ℝ) := by
  rw [GenContFract.of_h_eq_floor]
  cases L with
  | nil => exact absurd rfl hL.1
  | cons a l =>
    rw [periodicCF_floor hL]
    simp

/-- The `(n + 1)`-th partial quotient of Mathlib's `GenContFract.of (periodicCF L)` is
`L[(n + 1) % L.length]`, proving exact periodicity of the canonical continued fraction. -/
public theorem periodicCF_gcf_s_get? (L : List ℕ) (hL : IsValidPeriod L) (n : ℕ) :
    (GenContFract.of (periodicCF L)).s.get? n =
      some ⟨1,
        (L[(n + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL.ne_nil)) : ℝ)⟩ := by
  have haux : ∀ (m : ℕ) {M : List ℕ} (hM : IsValidPeriod M),
      (GenContFract.of (periodicCF M)).s.get? m =
        some ⟨1, ((rotate1^[m + 1] M)[0]'(by
          rw [rotate1_length_iterate]
          exact List.length_pos_of_ne_nil hM.1) : ℝ)⟩ := by
    intro m
    induction m with
    | zero =>
      intro M hM
      have hhead : (GenContFract.of (periodicCF M)).s.get? 0 =
          (GenContFract.of (periodicCF M)).s.head := rfl
      rw [hhead, GenContFract.of_s_head (periodicCF_fract_ne_zero hM),
        periodicCF_inv_fract hM]
      have hrot := isValidPeriod_rotate1 hM
      cases hR : rotate1 M with
      | nil => exact absurd hR hrot.1
      | cons b r =>
        have hfl := periodicCF_floor (hR ▸ hrot)
        simp [hR, hfl]
    | succ m ih =>
      intro M hM
      rw [GenContFract.of_s_succ, periodicCF_inv_fract hM, ih (isValidPeriod_rotate1 hM)]
      simp only [Function.iterate_succ_apply]
  rw [haux n hL, rotate1_iterate_getElem_zero hL.ne_nil (n + 1)]

/-- The convergents of Mathlib's `GenContFract.of (periodicCF L)` converge to `periodicCF L`. -/
public theorem periodicCF_convs_converge (L : List ℕ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, |periodicCF L - (GenContFract.of (periodicCF L)).convs n| < ε :=
  GenContFract.of_convergence_epsilon (periodicCF L)

/-! ## Section 4: Galois's Main Theorem (Théorème) and Corollaries -/

/-- **Galois's Main Theorem (Théorème, Galois 1828, p. 294 / Œuvres p. 2)**:
If a root of a rational polynomial equation `P(x) = 0` of arbitrary degree is a purely periodic
continued fraction `A = periodicCF L`, then `P` necessarily has another root `-1 / B`, where
`B = periodicCF L.reverse` is the purely periodic continued fraction with the reversed period. -/
public theorem galois_theorem (P : Polynomial ℚ) (L : List ℕ) (hL : IsValidPeriod L)
    (hroot : Polynomial.aeval (periodicCF L) P = 0) :
    Polynomial.aeval (-1 / periodicCF L.reverse) P = 0 ∧
    -1 / periodicCF L.reverse ≠ periodicCF L := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, rfl⟩ := quad_dvd_of_irrational_root (periodicQuad_natDegree hL)
      (periodicCF_irrational L hL) (periodicCF_aeval_periodicQuad hL) hroot
    simp only [map_mul, periodicCF_neg_inv_reverse_aeval hL, zero_mul]
  · have h1 : 1 < periodicCF L := periodicCF_gt_one hL
    have h2 : 1 < periodicCF L.reverse := periodicCF_gt_one hL.reverse
    have hneg : -1 / periodicCF L.reverse < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by linarith)
    exact ne_of_lt (by linarith)

/-- **Galois's Theorem, unit-interval case (Galois 1828, Œuvres p. 3)**:
If a root of `P(x) = 0` is a purely periodic continued fraction `0 < x < 1` of the form
`x = 1 / periodicCF L`, then `P` necessarily has another root `-periodicCF L.reverse`
(which equals `-1 / (1 / periodicCF L.reverse)`). -/
public theorem galois_theorem_unit_interval (P : Polynomial ℚ) (L : List ℕ) (hL : IsValidPeriod L)
    (hroot : Polynomial.aeval (1 / periodicCF L) P = 0) :
    Polynomial.aeval (-periodicCF L.reverse) P = 0 ∧
    -periodicCF L.reverse ≠ 1 / periodicCF L := by
  set m := cfMat L
  set Q : Polynomial ℚ :=
    C (m.p' : ℚ) * X ^ 2 - C ((m.q' : ℚ) - m.p) * X - C (m.q : ℚ)
  have hp' : m.p' ≠ 0 := Nat.ne_of_gt (cfMat_bounds hL).2.1
  have hdeg : Q.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
    · simp [Q, hp']
  have hx : 0 < periodicCF L := by linarith [periodicCF_gt_one hL]
  have hy : 0 < periodicCF L.reverse := by linarith [periodicCF_gt_one hL.reverse]
  have hx_ne : periodicCF L ≠ 0 := ne_of_gt hx
  have hy_ne : periodicCF L.reverse ≠ 0 := ne_of_gt hy
  have hirr : Irrational (1 / periodicCF L) := by
    rw [one_div]
    exact (periodicCF_irrational L hL).inv
  have hQ1 : Polynomial.aeval (1 / periodicCF L) Q = 0 := by
    have hquad := periodicCF_quad_eq_zero hL
    simp only [Q, map_sub, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast, Rat.cast_natCast]
    field_simp [hx_ne]
    linarith
  have hQ2 : Polynomial.aeval (-periodicCF L.reverse) Q = 0 := by
    have hquad := periodicCF_neg_inv_reverse_quad_eq_zero hL
    field_simp [hy_ne] at hquad
    simp only [Q, map_sub, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast, Rat.cast_natCast]
    linarith
  obtain ⟨R, rfl⟩ := quad_dvd_of_irrational_root hdeg hirr hQ1 hroot
  refine ⟨by simp [map_mul, hQ2], ?_⟩
  have hpos : 0 < 1 / periodicCF L := one_div_pos.mpr hx
  linarith

/-- **Galois's Theorem, negative unit-interval case (Galois 1828, Œuvres p. 4)**:
If a root of `P(x) = 0` is `-1 / periodicCF L` (lying in `(-1, 0)`), then `P` necessarily has
another root `periodicCF L.reverse > 1`. -/
public theorem galois_theorem_neg_unit_interval (P : Polynomial ℚ) (L : List ℕ)
    (hL : IsValidPeriod L) (hroot : Polynomial.aeval (-1 / periodicCF L) P = 0) :
    Polynomial.aeval (periodicCF L.reverse) P = 0 ∧
    periodicCF L.reverse ≠ -1 / periodicCF L := by
  have hrev := hL.reverse
  have hroot' : Polynomial.aeval (-1 / periodicCF L.reverse.reverse) P = 0 := by
    simpa only [List.reverse_reverse] using hroot
  have hirr : Irrational (-1 / periodicCF L.reverse.reverse) := by
    rw [neg_div, one_div]
    exact (periodicCF_irrational L.reverse.reverse hrev.reverse).inv.neg
  obtain ⟨R, rfl⟩ := quad_dvd_of_irrational_root (periodicQuad_natDegree hrev) hirr
    (periodicCF_neg_inv_reverse_aeval hrev) hroot'
  refine ⟨by simp only [map_mul, periodicCF_aeval_periodicQuad hrev, zero_mul], ?_⟩
  have h1 : 1 < periodicCF L := periodicCF_gt_one hL
  have h2 : 1 < periodicCF L.reverse := periodicCF_gt_one hrev
  have hneg : -1 / periodicCF L < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  exact ne_of_gt (by linarith)

/-- **Bounds on the two conjugate roots (Galois 1828, Œuvres p. 4)**:
For any valid period `L`, `A = periodicCF L > 1` while `-1 / periodicCF L.reverse` lies strictly
between `-1` and `0`. -/
public theorem galois_reduced_bounds (L : List ℕ) (hL : IsValidPeriod L) :
    1 < periodicCF L ∧ -1 < -1 / periodicCF L.reverse ∧ -1 / periodicCF L.reverse < 0 := by
  have hA : 1 < periodicCF L := periodicCF_gt_one hL
  have hB : 1 < periodicCF L.reverse := periodicCF_gt_one hL.reverse
  have hBpos : 0 < periodicCF L.reverse := by linarith
  have hinv_lt : 1 / periodicCF L.reverse < 1 := (div_lt_one hBpos).mpr hB
  have hinv_pos : 0 < 1 / periodicCF L.reverse := one_div_pos.mpr hBpos
  refine ⟨hA, ?_, ?_⟩
  · rw [neg_div]; linarith
  · rw [neg_div]; linarith

/-- For any rational quadratic `a x² + b x + c = 0` having `periodicCF L` as a root, its other
root is `-1 / periodicCF L.reverse`. -/
lemma galois_quadratic_other_root {a b c : ℚ} (ha : a ≠ 0) {L : List ℕ} (hL : IsValidPeriod L)
    {x' : ℝ}
    (h1 : (a : ℝ) * (periodicCF L) ^ 2 + b * periodicCF L + c = 0)
    (h2 : (a : ℝ) * x' ^ 2 + b * x' + c = 0)
    (hne : x' ≠ periodicCF L) :
    x' = -1 / periodicCF L.reverse := by
  set x := periodicCF L
  set y := -1 / periodicCF L.reverse
  let Q : Polynomial ℚ := C a * X ^ 2 + C b * X + C c
  have hQ1 : Polynomial.aeval x Q = 0 := by
    simp [Q, h1]
  obtain ⟨hQ2, hne_yx⟩ := galois_theorem Q L hL hQ1
  have h3 : (a : ℝ) * y ^ 2 + b * y + c = 0 := by
    simpa [Q] using hQ2
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hsub1 : (x' - x) * ((a : ℝ) * (x' + x) + b) = 0 := by
    linear_combination h2 - h1
  have hsum1 : (a : ℝ) * (x' + x) + b = 0 :=
    (mul_eq_zero.mp hsub1).resolve_left (sub_ne_zero.mpr hne)
  have hsub2 : (y - x) * ((a : ℝ) * (y + x) + b) = 0 := by
    linear_combination h3 - h1
  have hsum2 : (a : ℝ) * (y + x) + b = 0 :=
    (mul_eq_zero.mp hsub2).resolve_left (sub_ne_zero.mpr hne_yx)
  have hdiff : (a : ℝ) * (x' - y) = 0 := by
    linear_combination hsum1 - hsum2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha')

/-! ## Section 5: Galois's Converse Theorem (Réciproque, Œuvres pp. 4–5) -/

/-- **Galois's pre-period elimination theorem (Galois 1828, Œuvres pp. 4–5)**:
If an eventually periodic continued fraction `x = cfEval P (periodicCF L)` (with positive
pre-period `P`) is a root of a rational quadratic whose conjugate root `x'` satisfies
`-1 < x' < 0`, then `x` is already *purely* periodic and `x' = -1 / periodicCF L'.reverse`. -/
public theorem galois_preperiod_elimination (P L : List ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hL : IsValidPeriod L)
    {a b c : ℚ} (ha : a ≠ 0) (x' : ℝ)
    (hx : (a : ℝ) * (cfEval P (periodicCF L)) ^ 2 + b * cfEval P (periodicCF L) + c = 0)
    (hx' : (a : ℝ) * x' ^ 2 + b * x' + c = 0)
    (hne : x' ≠ cfEval P (periodicCF L))
    (hlo : -1 < x') (hhi : x' < 0) :
    ∃ L', IsValidPeriod L' ∧
      cfEval P (periodicCF L) = periodicCF L' ∧
      x' = -1 / periodicCF L'.reverse := by
  induction P generalizing a b c x' with
  | nil =>
    exact ⟨L, hL, rfl, galois_quadratic_other_root ha hL hx hx' hne⟩
  | cons p P' ih =>
    have hp : 1 ≤ p := hP p (by simp)
    have hP' : ∀ r ∈ P', 1 ≤ r := fun r hr => hP r (by simp [hr])
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    set y := cfEval P' (periodicCF L)
    have hy_pos : 0 < y := cfEval_pos hP' (lt_trans zero_lt_one (periodicCF_gt_one hL))
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    have hx_eq : cfEval (p :: P') (periodicCF L) = (p : ℝ) + 1 / y := rfl
    have hxp_lt : x' - (p : ℝ) < -1 := by linarith
    have hxp_ne : x' - (p : ℝ) ≠ 0 := by linarith
    set y' := 1 / (x' - (p : ℝ))
    have hy'_hi : y' < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
    have hy'_lo : -1 < y' := by
      dsimp only [y']
      rw [lt_div_iff_of_neg (by linarith)]
      linarith
    set a' : ℚ := a * (p : ℚ) ^ 2 + b * (p : ℚ) + c
    set b' : ℚ := 2 * a * (p : ℚ) + b
    set c' : ℚ := a
    have ha' : a' ≠ 0 := by
      intro h0
      have h0R : (a : ℝ) * (p : ℝ) ^ 2 + (b : ℝ) * (p : ℝ) + (c : ℝ) = 0 := by
        exact_mod_cast h0
      have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have h1 : (cfEval (p :: P') (periodicCF L) - x') *
          ((a : ℝ) * (cfEval (p :: P') (periodicCF L) + x') + (b : ℝ)) = 0 := by
        linear_combination hx - hx'
      have h2 : (a : ℝ) * (cfEval (p :: P') (periodicCF L) + x') + (b : ℝ) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
      have h3 : ((p : ℝ) - x') * ((a : ℝ) * ((p : ℝ) + x') + (b : ℝ)) = 0 := by
        linear_combination h0R - hx'
      have h4 : (a : ℝ) * ((p : ℝ) + x') + (b : ℝ) = 0 :=
        (mul_eq_zero.mp h3).resolve_left (by linarith)
      have h5 : (a : ℝ) * (cfEval (p :: P') (periodicCF L) - (p : ℝ)) = 0 := by
        linear_combination h2 - h4
      have h6 : cfEval (p :: P') (periodicCF L) - (p : ℝ) = 0 :=
        (mul_eq_zero.mp h5).resolve_left haR
      have hinv : 0 < 1 / y := one_div_pos.mpr hy_pos
      linarith [hx_eq]
    have hy_quad : (a' : ℝ) * y ^ 2 + (b' : ℝ) * y + (c' : ℝ) = 0 := by
      have hrel : (a' : ℝ) * y ^ 2 + (b' : ℝ) * y + (c' : ℝ) =
          y ^ 2 * ((a : ℝ) * ((p : ℝ) + 1 / y) ^ 2 + (b : ℝ) * ((p : ℝ) + 1 / y) + (c : ℝ)) := by
        dsimp only [a', b', c']
        push_cast
        field_simp [hy_ne]
        ring
      rw [hrel, ← hx_eq, hx, mul_zero]
    have hy'_quad : (a' : ℝ) * y' ^ 2 + (b' : ℝ) * y' + (c' : ℝ) = 0 := by
      have hrel : (a' : ℝ) * y' ^ 2 + (b' : ℝ) * y' + (c' : ℝ) =
          y' ^ 2 * ((a : ℝ) * x' ^ 2 + (b : ℝ) * x' + (c : ℝ)) := by
        dsimp only [a', b', c', y']
        push_cast
        field_simp [hxp_ne]
        ring
      rw [hrel, hx', mul_zero]
    have hy'_ne : y' ≠ y := ne_of_lt (lt_trans hy'_hi hy_pos)
    obtain ⟨L', hL', hy_per, hy'_per⟩ :=
      ih hP' ha' y' hy_quad hy'_quad hy'_ne hy'_lo hy'_hi
    obtain ⟨q, R, hrev⟩ : ∃ q R, L'.reverse = q :: R := by
      cases h : L'.reverse with
      | nil => exact absurd h hL'.reverse.1
      | cons q R => exact ⟨q, R, rfl⟩
    set L₀ := R.reverse
    have hL'_eq : L' = L₀ ++ [q] := by
      have h := congrArg List.reverse hrev
      simpa [L₀] using h
    have hqR_valid : IsValidPeriod (q :: R) := hrev ▸ hL'.reverse
    have hper_eq : periodicCF (q :: R) = (p : ℝ) - x' := by
      have h1 : 1 / (x' - (p : ℝ)) = -1 / periodicCF (q :: R) := by
        rw [← hrev]; exact hy'_per
      have hpos : 0 < periodicCF (q :: R) := lt_trans zero_lt_one (periodicCF_gt_one hqR_valid)
      have hne0 : periodicCF (q :: R) ≠ 0 := ne_of_gt hpos
      field_simp [hxp_ne, hne0] at h1
      linarith
    have hq_eq_p : q = p := by
      have hfl1 : ⌊periodicCF (q :: R)⌋ = (q : ℤ) := periodicCF_floor hqR_valid
      have hfl2 : ⌊(p : ℝ) - x'⌋ = (p : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hper_eq] at hfl1
      have : (q : ℤ) = (p : ℤ) := hfl1.symm.trans hfl2
      exact_mod_cast this
    rw [hq_eq_p] at hL'_eq
    have hL'' : IsValidPeriod (p :: L₀) := by
      refine ⟨List.cons_ne_nil p L₀, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hp
      · exact hL'.2 r (by rw [hL'_eq]; simp [hr])
    have hx_pos : 0 < cfEval (p :: P') (periodicCF L) := by
      rw [hx_eq]
      have : 0 < 1 / y := one_div_pos.mpr hy_pos
      linarith
    have hfix : cfEval (p :: L₀) (cfEval (p :: P') (periodicCF L)) =
        cfEval (p :: P') (periodicCF L) := by
      change (p : ℝ) + 1 / cfEval L₀ (cfEval [p] y) = (p : ℝ) + 1 / y
      rw [← cfEval_append, ← hL'_eq, hy_per, periodicCF_fixed_point hL', ← hy_per]
    have hx_per : cfEval (p :: P') (periodicCF L) = periodicCF (p :: L₀) :=
      periodicCF_unique hL'' hx_pos hfix
    refine ⟨p :: L₀, hL'', hx_per, ?_⟩
    rw [hx_per] at hx hne
    exact galois_quadratic_other_root ha hL'' hx hx' hne

/-- A reduced quadratic irrational with its defining integer quadratic `a x² + b x + c = 0`
(`a > 0`), irrational root `x > 1`, and conjugate root `-1 < x' < 0`. -/
private structure ReducedQuad where
  /-- Leading integer coefficient `a > 0` of `a x² + b x + c = 0`. -/
  a : ℤ
  /-- Linear integer coefficient `b` of `a x² + b x + c = 0`. -/
  b : ℤ
  /-- Constant integer coefficient `c` of `a x² + b x + c = 0`. -/
  c : ℤ
  /-- The reduced irrational root `x > 1`. -/
  x : ℝ
  /-- The conjugate root `-1 < x' < 0`. -/
  x' : ℝ
  ha : 0 < a
  hirr : Irrational x
  hx_gt_one : 1 < x
  hx'_gt : -1 < x'
  hx'_lt : x' < 0
  hroot : (a : ℝ) * x ^ 2 + b * x + c = 0
  hroot' : (a : ℝ) * x' ^ 2 + b * x' + c = 0

/-- Discriminant `b² - 4ac` of a `ReducedQuad`. -/
private def ReducedQuad.disc (r : ReducedQuad) : ℤ := r.b ^ 2 - 4 * r.a * r.c

/-- In a `ReducedQuad`, the constant term `c` is negative and the discriminant is positive,
with all coefficients bounded by the discriminant. -/
private lemma ReducedQuad.coeff_bounds (r : ReducedQuad) :
    r.c < 0 ∧ 0 < r.disc ∧
    1 ≤ r.a ∧ r.a ≤ r.disc ∧
    -r.disc ≤ r.c ∧ r.c ≤ -1 ∧
    -r.disc ≤ r.b ∧ r.b ≤ r.disc := by
  have ha_pos : (0 : ℝ) < r.a := by exact_mod_cast r.ha
  have hne : r.x - r.x' ≠ 0 := by linarith [r.hx_gt_one, r.hx'_lt]
  have hsum : (r.a : ℝ) * (r.x + r.x') + r.b = 0 := by
    have hsub : (r.x - r.x') * ((r.a : ℝ) * (r.x + r.x') + r.b) = 0 := by
      linear_combination r.hroot - r.hroot'
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hprod : (r.c : ℝ) = (r.a : ℝ) * r.x * r.x' := by
    linear_combination r.hroot - r.x * hsum
  have hc_real : (r.c : ℝ) < 0 := by
    rw [hprod]
    have hax : 0 < (r.a : ℝ) * r.x := by nlinarith [r.hx_gt_one]
    nlinarith [r.hx'_lt]
  have hc : r.c < 0 := by exact_mod_cast hc_real
  have ha1 : 1 ≤ r.a := r.ha
  have hc1 : r.c ≤ -1 := by omega
  unfold ReducedQuad.disc
  refine ⟨hc, ?_, ha1, ?_, ?_, hc1, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg r.b, sq_nonneg (r.b - 1), sq_nonneg (r.b + 1)]

/-- Partial quotient `m = ⌊r.x⌋` of a `ReducedQuad`, as a natural number `≥ 1`. -/
private noncomputable def ReducedQuad.quotNat (r : ReducedQuad) : ℕ := Int.toNat ⌊r.x⌋

/-- `r.quotNat ≥ 1` and `(r.quotNat : ℝ) = ⌊r.x⌋`. -/
private lemma ReducedQuad.quotNat_spec (r : ReducedQuad) :
    1 ≤ r.quotNat ∧ (r.quotNat : ℝ) = (⌊r.x⌋ : ℝ) := by
  have hfl : (1 : ℤ) ≤ ⌊r.x⌋ := Int.le_floor.mpr (by push_cast; linarith [r.hx_gt_one])
  dsimp only [quotNat]
  refine ⟨by omega, ?_⟩
  exact_mod_cast Int.toNat_of_nonneg (by omega)

/-- All invariants preserved by one Gauss-map step on a `ReducedQuad`. -/
private lemma ReducedQuad.step_props (r : ReducedQuad) :
    0 < -(r.a * ⌊r.x⌋ ^ 2 + r.b * ⌊r.x⌋ + r.c) ∧
    Irrational (1 / (r.x - (⌊r.x⌋ : ℤ))) ∧
    1 < 1 / (r.x - (⌊r.x⌋ : ℤ)) ∧
    -1 < 1 / (r.x' - (⌊r.x⌋ : ℤ)) ∧
    1 / (r.x' - (⌊r.x⌋ : ℤ)) < 0 ∧
    ((-(r.a * ⌊r.x⌋ ^ 2 + r.b * ⌊r.x⌋ + r.c) : ℤ) : ℝ) * (1 / (r.x - (⌊r.x⌋ : ℤ))) ^ 2 +
      ((-(2 * r.a * ⌊r.x⌋ + r.b) : ℤ) : ℝ) * (1 / (r.x - (⌊r.x⌋ : ℤ))) + ((-r.a : ℤ) : ℝ) = 0 ∧
    ((-(r.a * ⌊r.x⌋ ^ 2 + r.b * ⌊r.x⌋ + r.c) : ℤ) : ℝ) * (1 / (r.x' - (⌊r.x⌋ : ℤ))) ^ 2 +
      ((-(2 * r.a * ⌊r.x⌋ + r.b) : ℤ) : ℝ) * (1 / (r.x' - (⌊r.x⌋ : ℤ))) + ((-r.a : ℤ) : ℝ) = 0 := by
  set m : ℤ := ⌊r.x⌋
  have hm_ge : (1 : ℤ) ≤ m := Int.le_floor.mpr (by exact_mod_cast le_of_lt r.hx_gt_one)
  have hm_ge_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hm_le : (m : ℝ) ≤ r.x := Int.floor_le r.x
  have hm_lt : r.x < (m : ℝ) + 1 := Int.lt_floor_add_one r.x
  have hx_ne_m : r.x ≠ (m : ℝ) := r.hirr.ne_int m
  have hxm_pos : 0 < r.x - (m : ℝ) := sub_pos.mpr (lt_of_le_of_ne hm_le (Ne.symm hx_ne_m))
  have hxm_lt : r.x - (m : ℝ) < 1 := by linarith
  have hx'm_lt_neg_one : r.x' - (m : ℝ) < -1 := by linarith [r.hx'_lt]
  have hx'm_neg : r.x' - (m : ℝ) < 0 := by linarith
  have ha_pos : (0 : ℝ) < (r.a : ℝ) := by exact_mod_cast r.ha
  have hsub_ne : r.x - r.x' ≠ 0 := by linarith [r.hx_gt_one, r.hx'_lt]
  have hb : (r.b : ℝ) = -(r.a : ℝ) * (r.x + r.x') := by
    have hdiff : (r.x - r.x') * ((r.a : ℝ) * (r.x + r.x') + r.b) = 0 := by
      linear_combination r.hroot - r.hroot'
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd h hsub_ne
    · linarith
  have hc : (r.c : ℝ) = (r.a : ℝ) * r.x * r.x' := by
    linear_combination r.hroot - r.x * (by linarith [hb] : (r.b : ℝ) + (r.a : ℝ) * (r.x + r.x') = 0)
  have hquad_m : (r.a : ℝ) * (m : ℝ) ^ 2 + (r.b : ℝ) * (m : ℝ) + (r.c : ℝ) =
      (r.a : ℝ) * ((m : ℝ) - r.x) * ((m : ℝ) - r.x') := by
    rw [hb, hc]
    ring
  have h1_real : (0 : ℝ) < (-(r.a * m ^ 2 + r.b * m + r.c) : ℤ) := by
    push_cast
    have hneg : (r.a : ℝ) * ((m : ℝ) - r.x) * ((m : ℝ) - r.x') < 0 := by
      have hm_sub_x : (m : ℝ) - r.x < 0 := by linarith
      have hm_sub_x' : 0 < (m : ℝ) - r.x' := by linarith [r.hx'_lt]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos hm_sub_x) hm_sub_x'
    linarith [hquad_m]
  refine ⟨by exact_mod_cast h1_real, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨q, hq⟩
    apply r.hirr
    refine ⟨q⁻¹ + m, ?_⟩
    push_cast
    have hinv : (q : ℝ)⁻¹ = r.x - (m : ℝ) := by rw [hq, one_div, inv_inv]
    linarith
  · exact one_lt_one_div hxm_pos hxm_lt
  · rw [lt_div_iff_of_neg hx'm_neg]
    linarith
  · exact one_div_neg.mpr hx'm_neg
  · push_cast
    have hne : r.x - (m : ℝ) ≠ 0 := ne_of_gt hxm_pos
    field_simp [hne]
    linear_combination -r.hroot
  · push_cast
    have hne' : r.x' - (m : ℝ) ≠ 0 := ne_of_lt hx'm_neg
    field_simp [hne']
    linear_combination -r.hroot'

/-- One Gauss-map step on a `ReducedQuad` produces another `ReducedQuad` with the same
discriminant. -/
private noncomputable def ReducedQuad.step (r : ReducedQuad) : ReducedQuad :=
  let m : ℤ := ⌊r.x⌋
  let ⟨ha', hirr', hgt', hlo', hhi', hroot₁, hroot₂⟩ := r.step_props
  { a := -(r.a * m ^ 2 + r.b * m + r.c)
    b := -(2 * r.a * m + r.b)
    c := -r.a
    x := 1 / (r.x - m)
    x' := 1 / (r.x' - m)
    ha := ha'
    hirr := hirr'
    hx_gt_one := hgt'
    hx'_gt := hlo'
    hx'_lt := hhi'
    hroot := hroot₁
    hroot' := hroot₂ }

/-- One Gauss-map step preserves the discriminant `b² - 4ac`. -/
private lemma ReducedQuad.step_disc (r : ReducedQuad) : r.step.disc = r.disc := by
  simp only [ReducedQuad.disc, ReducedQuad.step]
  ring

/-- `r.x = r.quotNat + 1 / r.step.x`. -/
private lemma ReducedQuad.x_eq_step (r : ReducedQuad) :
    r.x = (r.quotNat : ℝ) + 1 / r.step.x := by
  simp only [ReducedQuad.step, r.quotNat_spec.2, one_div_one_div]
  ring

/-- Two `ReducedQuad`s with the same integer coefficients `(a, b, c)` have the same positive
root `x`. -/
private lemma ReducedQuad.x_eq_of_coeffs_eq {r₁ r₂ : ReducedQuad}
    (ha : r₁.a = r₂.a) (hb : r₁.b = r₂.b) (hc : r₁.c = r₂.c) : r₁.x = r₂.x := by
  have h1 := r₁.hroot
  have h2 := r₂.hroot
  rw [← ha, ← hb, ← hc] at h2
  have hsub : (r₁.x - r₂.x) * ((r₁.a : ℝ) * (r₁.x + r₂.x) + r₁.b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp hsub with h | h
  · linarith
  · exfalso
    have ha_pos : (0 : ℝ) < r₁.a := by exact_mod_cast r₁.ha
    have hc_neg : (r₁.c : ℝ) < 0 := by exact_mod_cast r₁.coeff_bounds.1
    have hx1 : 0 < r₁.x := by linarith [r₁.hx_gt_one]
    have hx2 : 0 < r₂.x := by linarith [r₂.hx_gt_one]
    have hprod : (r₁.a : ℝ) * r₁.x * r₂.x = r₁.c := by
      linear_combination -h1 + r₁.x * h
    have hpos : 0 < (r₁.a : ℝ) * r₁.x * r₂.x := by positivity
    linarith

/-- Iterating `ReducedQuad.step` eventually repeats its positive root (Lagrange's pigeonhole
argument on bounded triples `(a, b, c)` with fixed discriminant). -/
private lemma ReducedQuad.iterate_repeats (r : ReducedQuad) :
    ∃ i j : ℕ, i < j ∧ (ReducedQuad.step^[i] r).x = (ReducedQuad.step^[j] r).x := by
  have hdisc : ∀ k : ℕ, (ReducedQuad.step^[k] r).disc = r.disc := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ReducedQuad.step_disc, ih]
  let Δ : ℤ := r.disc
  let T : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 1 Δ ×ˢ (Finset.Icc (-Δ) Δ ×ˢ Finset.Icc (-Δ) (-1))
  let f : ℕ → ℤ × ℤ × ℤ := fun k =>
    ((ReducedQuad.step^[k] r).a, (ReducedQuad.step^[k] r).b, (ReducedQuad.step^[k] r).c)
  have hmaps : ∀ k ∈ Finset.range (T.card + 1), f k ∈ T := by
    intro k _
    have hb := (ReducedQuad.step^[k] r).coeff_bounds
    rw [hdisc k] at hb
    simp only [T, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hb.2.2.1, hb.2.2.2.1⟩, ⟨hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩,
      ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩⟩
  obtain ⟨i, _, j, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  simp only [f, Prod.mk.injEq] at heq
  have hx : (ReducedQuad.step^[i] r).x = (ReducedQuad.step^[j] r).x :=
    ReducedQuad.x_eq_of_coeffs_eq heq.1 heq.2.1 heq.2.2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨i, j, hlt, hx⟩
  · exact ⟨j, i, hlt, hx.symm⟩

/-- Collecting the first `n` partial quotients along the Gauss-map orbit of `r`. -/
private noncomputable def ReducedQuad.partialQuots (r : ReducedQuad) : ℕ → List ℕ
  | 0 => []
  | n + 1 => r.quotNat :: (r.step.partialQuots n)

/-- `r.x = cfEval (r.partialQuots n) (ReducedQuad.step^[n] r).x`. -/
private lemma ReducedQuad.x_eq_cfEval_partialQuots (r : ReducedQuad) (n : ℕ) :
    r.x = cfEval (r.partialQuots n) (ReducedQuad.step^[n] r).x ∧
    (∀ p ∈ r.partialQuots n, 1 ≤ p) ∧ (r.partialQuots n).length = n := by
  induction n generalizing r with
  | zero =>
    simp [ReducedQuad.partialQuots]
  | succ n ih =>
    obtain ⟨hx, hpos, hlen⟩ := ih r.step
    refine ⟨?_, ?_, ?_⟩
    · simp only [ReducedQuad.partialQuots, cfEval, Function.iterate_succ_apply]
      rw [← hx]
      exact r.x_eq_step
    · intro p hp
      simp only [ReducedQuad.partialQuots, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact r.quotNat_spec.1
      · exact hpos p hp
    · simp [ReducedQuad.partialQuots, hlen]

/-- **Galois's Converse Theorem (Réciproque, Galois 1828, Œuvres pp. 4–5)**:
If an integer quadratic equation `a x² + b x + c = 0` (`a ≠ 0`) has an irrational root `x > 1`
whose conjugate root `x'` satisfies `-1 < x' < 0`, then `x` is a purely periodic continued
fraction `x = periodicCF L` and `x' = -1 / periodicCF L.reverse`. -/
public theorem galois_converse_reduced_quadratic {a b c : ℤ} (ha : a ≠ 0) (x x' : ℝ)
    (hirr : Irrational x) (hx : 1 < x) (hlo : -1 < x') (hhi : x' < 0)
    (hroot : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (hroot' : (a : ℝ) * x' ^ 2 + b * x' + c = 0) :
    ∃ L, IsValidPeriod L ∧ x = periodicCF L ∧ x' = -1 / periodicCF L.reverse := by
  have ⟨a', b', c', ha', hroot₁, hroot₂⟩ :
      ∃ a' b' c' : ℤ, 0 < a' ∧
        (a' : ℝ) * x ^ 2 + b' * x + c' = 0 ∧
        (a' : ℝ) * x' ^ 2 + b' * x' + c' = 0 := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact ⟨-a, -b, -c, by omega, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨a, b, c, hgt, hroot, hroot'⟩
  let r : ReducedQuad :=
    { a := a', b := b', c := c', x := x, x' := x',
      ha := ha', hirr := hirr, hx_gt_one := hx, hx'_gt := hlo, hx'_lt := hhi,
      hroot := hroot₁, hroot' := hroot₂ }
  obtain ⟨i, j, hij, heq⟩ := r.iterate_repeats
  let r_i := ReducedQuad.step^[i] r
  let k := j - i
  have hki : k + i = j := by omega
  have hstep_eq : (ReducedQuad.step^[k] r_i).x = r_i.x := by
    change (ReducedQuad.step^[k] (ReducedQuad.step^[i] r)).x = (ReducedQuad.step^[i] r).x
    rw [← Function.iterate_add_apply, hki, ← heq]
  let L := r_i.partialQuots k
  obtain ⟨hri_eq, hL_pos, hL_len⟩ := r_i.x_eq_cfEval_partialQuots k
  have hL : IsValidPeriod L := by
    refine ⟨?_, hL_pos⟩
    intro h
    change L.length = k at hL_len
    rw [h] at hL_len
    simp at hL_len
    omega
  have hfix : r_i.x = cfEval L r_i.x := by
    calc r_i.x = cfEval L (ReducedQuad.step^[k] r_i).x := hri_eq
      _ = cfEval L r_i.x := by rw [hstep_eq]
  have hri_per : r_i.x = periodicCF L :=
    periodicCF_unique hL (by linarith [r_i.hx_gt_one]) hfix.symm
  let P := r.partialQuots i
  obtain ⟨hr_eq, hP_pos, _⟩ := r.x_eq_cfEval_partialQuots i
  have hx_cf : x = cfEval P (periodicCF L) := by
    calc x = r.x := rfl
      _ = cfEval P (ReducedQuad.step^[i] r).x := hr_eq
      _ = cfEval P (periodicCF L) := by rw [← hri_per]
  obtain ⟨L', hL', hxL', hx'L'⟩ :=
    galois_preperiod_elimination P L hP_pos hL
      (a := (a : ℚ)) (b := (b : ℚ)) (c := (c : ℚ))
      (by exact_mod_cast ha) x'
      (by rw [← hx_cf]; push_cast; exact hroot)
      (by push_cast; exact hroot')
      (by linarith) hlo hhi
  exact ⟨L', hL', hx_cf.trans hxL', hx'L'⟩

/-! ## Section 6: Symmetric (palindromic) periods and `a x² - b x - a = 0` (Œuvres pp. 5–6) -/

/-- **Forward theorem on symmetric periods (Galois 1828, Œuvres p. 5)**:
If `L` is a symmetric (palindromic) valid period (`L.reverse = L`), then `A = periodicCF L`
and `-1 / A` both satisfy `A x² - (A² - 1) x - A = 0`, and the integer quadratic `periodicQuad L`
has the symmetric form `a x² - b x - a = 0` with `a = (cfMat L).q ≥ 1` and
`b = (cfMat L).p - (cfMat L).q' ≥ 1`. -/
public theorem symmetric_period_quadratic (L : List ℕ) (hL : IsValidPeriod L)
    (hsym : L.reverse = L) :
    periodicCF L * (periodicCF L) ^ 2 - ((periodicCF L) ^ 2 - 1) * periodicCF L - periodicCF L = 0 ∧
    periodicCF L * (-1 / periodicCF L) ^ 2 - ((periodicCF L) ^ 2 - 1) * (-1 / periodicCF L) -
      periodicCF L = 0 ∧
    (cfMat L).p' = (cfMat L).q ∧ 1 ≤ (cfMat L).q ∧ (cfMat L).q' < (cfMat L).p ∧
    ((cfMat L).q : ℝ) * (periodicCF L) ^ 2 - (((cfMat L).p : ℝ) - (cfMat L).q') * periodicCF L -
      (cfMat L).q = 0 := by
  have hA : periodicCF L ≠ 0 := by
    have h := (galois_reduced_bounds L hL).1
    linarith
  have hT : (cfMat L).transpose = cfMat L := by
    rw [← cfMat_reverse, hsym]
  have hp'q : (cfMat L).p' = (cfMat L).q := by
    simpa [CFMat.transpose] using congrArg CFMat.q hT
  have hb := cfMat_bounds hL
  have hquad := periodicCF_quad_eq_zero hL
  rw [hp'q] at hquad
  refine ⟨by ring, ?_, hp'q, hb.2.2.1, hb.2.2.2.2.2.2.1, by linarith⟩
  field_simp
  ring

/-- For `a > 0` and `b > 0`, any positive root `x` of `a x² - b x - a = 0` satisfies `x > 1`,
and `-1 / x` is the other root and lies strictly in `(-1, 0)`. -/
lemma symmetric_quadratic_root_bounds {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {x : ℝ}
    (hx_pos : 0 < x) (hroot : (a : ℝ) * x ^ 2 - b * x - a = 0) :
    1 < x ∧ -1 < -1 / x ∧ -1 / x < 0 ∧
    (a : ℝ) * (-1 / x) ^ 2 - b * (-1 / x) - a = 0 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx1 : 1 < x := by
    by_contra h
    push Not at h
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  refine ⟨hx1, ?_, ?_, ?_⟩
  · rw [neg_div, neg_lt_neg_iff, div_lt_one hx_pos]
    exact hx1
  · exact div_neg_of_neg_of_pos (by norm_num) hx_pos
  · field_simp
    linarith

/-- **Converse theorem on symmetric periods (Galois 1828, Œuvres p. 6)**:
Every integer quadratic equation of the form `a x² - b x - a = 0` (`a > 0`, `b > 0`) with
irrational positive root `x > 0` has `x` expressible as a purely periodic continued fraction
with a symmetric (palindromic) period `L.reverse = L`. -/
public theorem symmetric_quadratic_periodic_symmetric {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) (hx_pos : 0 < x) (hirr : Irrational x)
    (hroot : (a : ℝ) * x ^ 2 - b * x - a = 0) :
    ∃ L, IsValidPeriod L ∧ L.reverse = L ∧ x = periodicCF L := by
  obtain ⟨hx_gt, hlo, hhi, hroot'⟩ := symmetric_quadratic_root_bounds ha hb hx_pos hroot
  have hroot1 : (a : ℝ) * x ^ 2 + ((-b : ℤ) : ℝ) * x + ((-a : ℤ) : ℝ) = 0 := by
    push_cast; linarith
  have hroot2 : (a : ℝ) * (-1 / x) ^ 2 + ((-b : ℤ) : ℝ) * (-1 / x) + ((-a : ℤ) : ℝ) = 0 := by
    push_cast; linarith
  obtain ⟨L, hL, hxL, hx'L⟩ :=
    galois_converse_reduced_quadratic (ne_of_gt ha) x (-1 / x) hirr hx_gt hlo hhi hroot1 hroot2
  have hy_pos : 0 < periodicCF L.reverse := by
    linarith [(galois_reduced_bounds L.reverse hL.reverse).1]
  have heq : periodicCF L.reverse = periodicCF L := by
    rw [← hxL]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hy_ne : periodicCF L.reverse ≠ 0 := ne_of_gt hy_pos
    field_simp at hx'L
    linarith
  have hrev : L.reverse = L := periodicCF_eq_of_length_eq hL.reverse hL (by simp) heq
  exact ⟨L, hL, hrev, hxL⟩

/-! ## Section 7: Galois's Worked Example `3 x² - 16 x + 18 = 0` and Non-Vacuity (Œuvres pp. 6–8) -/

/-- Algebraic identity used by Galois (Œuvres p. 7):
`p - 1 / q = (p - 1) + 1 / (1 + 1 / (q - 1))`. -/
public theorem galois_sub_inv_identity (p q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    p - 1 / q = (p - 1) + 1 / (1 + 1 / (q - 1)) := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h2 : 1 + 1 / (q - 1) = q / (q - 1) := by field_simp; ring
  rw [h2, one_div_div]
  field_simp
  ring

/-- **Galois's transformed equation `3 y² - 2 y - 3 = 0` (Œuvres p. 6)**:
The symmetric period `[1, 2, 1]` yields `y = periodicCF [1, 2, 1] = (1 + √10) / 3`, which is
the positive root of `3 y² - 2 y - 3 = 0`, with negative conjugate `-1 / y`. -/
public theorem galois_example_transformed :
    IsValidPeriod [1, 2, 1] ∧
    ([1, 2, 1] : List ℕ).reverse = [1, 2, 1] ∧
    periodicCF [1, 2, 1] = (1 + Real.sqrt 10) / 3 ∧
    3 * (periodicCF [1, 2, 1]) ^ 2 - 2 * periodicCF [1, 2, 1] - 3 = 0 ∧
    3 * (-1 / periodicCF [1, 2, 1]) ^ 2 - 2 * (-1 / periodicCF [1, 2, 1]) - 3 = 0 := by
  have hval : IsValidPeriod [1, 2, 1] := ⟨by simp, by intro a ha; simp at ha; omega⟩
  have hsym : ([1, 2, 1] : List ℕ).reverse = [1, 2, 1] := rfl
  have hmat : cfMat [1, 2, 1] = ⟨4, 3, 3, 2⟩ := rfl
  have hquad : 3 * (periodicCF [1, 2, 1]) ^ 2 - 2 * periodicCF [1, 2, 1] - 3 = 0 := by
    have h := (symmetric_period_quadratic [1, 2, 1] hval hsym).2.2.2.2.2
    rw [hmat] at h
    dsimp only at h
    norm_num at h
    linarith
  have hgt : 1 < periodicCF [1, 2, 1] := (galois_reduced_bounds [1, 2, 1] hval).1
  have hval_eq : periodicCF [1, 2, 1] = (1 + Real.sqrt 10) / 3 := by
    have hsq : (3 * periodicCF [1, 2, 1] - 1) ^ 2 = 10 := by
      linear_combination 3 * hquad
    have hpos : 0 ≤ 3 * periodicCF [1, 2, 1] - 1 := by linarith
    have hsqrt : 3 * periodicCF [1, 2, 1] - 1 = Real.sqrt 10 := by
      rw [← hsq, Real.sqrt_sq hpos]
    linarith
  have hquad_neg :
      3 * (-1 / periodicCF [1, 2, 1]) ^ 2 - 2 * (-1 / periodicCF [1, 2, 1]) - 3 = 0 := by
    have hne : periodicCF [1, 2, 1] ≠ 0 := by linarith
    field_simp
    linear_combination -hquad
  exact ⟨hval, hsym, hval_eq, hquad, hquad_neg⟩

/-- **Galois's worked example `3 x² - 16 x + 18 = 0` (Œuvres pp. 6–8) & Non-Vacuity Witness**:
The two distinct roots of `3 x² - 16 x + 18 = 0` are `x₁ = cfEval [3] (periodicCF [1, 2, 1])`
and `x₂ = 3 - periodicCF [1, 2, 1] = cfEval [1, 1, 1, 1] (periodicCF [1, 2, 1])`. -/
public theorem galois_example_roots :
    3 * (cfEval [3] (periodicCF [1, 2, 1])) ^ 2 - 16 * cfEval [3] (periodicCF [1, 2, 1]) + 18 = 0 ∧
    3 * (cfEval [1, 1, 1, 1] (periodicCF [1, 2, 1])) ^ 2 -
      16 * cfEval [1, 1, 1, 1] (periodicCF [1, 2, 1]) + 18 = 0 ∧
    cfEval [1, 1, 1, 1] (periodicCF [1, 2, 1]) = 3 - periodicCF [1, 2, 1] ∧
    cfEval [3] (periodicCF [1, 2, 1]) ≠ cfEval [1, 1, 1, 1] (periodicCF [1, 2, 1]) := by
  obtain ⟨_, _, hy_val, hy_eq, _⟩ := galois_example_transformed
  set y := periodicCF [1, 2, 1]
  have hy_pos : 0 < y := by
    rw [hy_val]
    positivity
  have h1 : 3 * (cfEval [3] y) ^ 2 - 16 * cfEval [3] y + 18 = 0 := by
    simp only [cfEval, Nat.cast_ofNat]
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    field_simp
    linear_combination -hy_eq
  have h3 : cfEval [1, 1, 1, 1] y = 3 - y := by
    rw [cfEval_eq_mobius (by simp) hy_pos]
    simp only [cfMat, CFMat.ofNat, CFMat.one, CFMat.mul]
    norm_num
    have hden : 3 * y + 2 ≠ 0 := by linarith
    field_simp
    linear_combination hy_eq
  have h2 : 3 * (cfEval [1, 1, 1, 1] y) ^ 2 - 16 * cfEval [1, 1, 1, 1] y + 18 = 0 := by
    rw [h3]
    linear_combination hy_eq
  have h4 : cfEval [3] y ≠ cfEval [1, 1, 1, 1] y := by
    rw [h3]
    simp only [cfEval, Nat.cast_ofNat]
    have hinv : 0 < 1 / y := one_div_pos.mpr hy_pos
    exact ne_of_gt (by linarith)
  exact ⟨h1, h2, h3, h4⟩

end Papers.galois_fractions_continues_1828
