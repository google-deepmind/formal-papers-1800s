/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: J. J. Sylvester (question), W. J. Curran Sharp (solution), Question 7382,
Mathematical Questions with their Solutions from the Educational Times 41 (1884), 21.
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq

/-! # Curran Sharp's count of the gaps below the product of two relatively prime integers -/

namespace Papers.curran_sharp_question_7382

@[expose] public section

open Finset Polynomial
open scoped BigOperators

/-- Index rectangle of the two finite geometric sums, including all four edges. -/
def box (p q : ℕ) : Finset (ℕ × ℕ) := range (q + 1) ×ˢ range (p + 1)

/-- Exponent of the monomial selected from a pair of terms. -/
def weight (p q : ℕ) (a : ℕ × ℕ) : ℕ := p * a.1 + q * a.2

/-- The actual generating polynomial in the published solution. -/
noncomputable def productPolynomial (p q : ℕ) : ℕ[X] :=
  (∑ i ∈ range (q + 1), X ^ (p * i)) * ∑ j ∈ range (p + 1), X ^ (q * j)

/-- Substitution of one counts all choices of one monomial from each factor. -/
theorem eval_one (p q : ℕ) :
    (productPolynomial p q).eval 1 = (p + 1) * (q + 1) := by
  simp [productPolynomial, eval_finsetSum, mul_comm]

/-- A coefficient counts the pairs yielding its exponent, with multiplicity. -/
theorem coeff_product (p q n : ℕ) :
    (productPolynomial p q).coeff n = ((box p q).filter fun a ↦ weight p q a = n).card := by
  rw [productPolynomial, sum_mul_sum, card_filter, box, sum_product]
  simp only [← pow_add, finsetSum_coeff, coeff_X_pow, weight, eq_comm]

private theorem mem_box {p q : ℕ} {a : ℕ × ℕ} :
    a ∈ box p q ↔ a.1 ≤ q ∧ a.2 ≤ p := by
  simp [box]

private def reflect (p q : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (q - a.1, p - a.2)

private theorem reflect_mem (p q : ℕ) (a : ℕ × ℕ) : reflect p q a ∈ box p q :=
  mem_box.mpr ⟨Nat.sub_le .., Nat.sub_le ..⟩

private theorem reflect_twice {p q : ℕ} {a : ℕ × ℕ} (h : a ∈ box p q) :
    reflect p q (reflect p q a) = a := by
  obtain ⟨ha, hb⟩ := mem_box.mp h
  ext1 <;> simp [reflect, Nat.sub_sub_self, ha, hb]

private theorem reflect_weight {p q : ℕ} {a : ℕ × ℕ} (h : a ∈ box p q) :
    weight p q (reflect p q a) + weight p q a = 2 * (p * q) := by
  obtain ⟨ha, hb⟩ := mem_box.mp h
  change p * (q - a.1) + q * (p - a.2) + (p * a.1 + q * a.2) = _
  calc
    _ = p * ((q - a.1) + a.1) + q * ((p - a.2) + a.2) := by simp only [Nat.mul_add]; omega
    _ = _ := by rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.mul_comm q p]; omega

private theorem reflected_filter_card {p q : ℕ} (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a ∈ box p q, P (weight p q a) ↔ Q (weight p q (reflect p q a))) :
    ((box p q).filter fun a ↦ P (weight p q a)).card =
      ((box p q).filter fun a ↦ Q (weight p q a)).card := by
  refine card_bij' (fun a _ ↦ reflect p q a) (fun a _ ↦ reflect p q a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨reflect_mem .., (h a h₁).mp h₂⟩
  · intro a ha
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨reflect_mem ..,
      (h (reflect p q a) (reflect_mem ..)).mpr (by rwa [reflect_twice h₁])⟩
  · intro a ha
    exact reflect_twice (mem_filter.mp ha).1
  · intro a ha
    exact reflect_twice (mem_filter.mp ha).1

/-- The coefficients at equal distances from the two ends agree. -/
theorem coeff_reflect {p q n : ℕ} (hn : n ≤ 2 * (p * q)) :
    (productPolynomial p q).coeff n = (productPolynomial p q).coeff (2 * (p * q) - n) := by
  rw [coeff_product, coeff_product]
  apply reflected_filter_card (p := p) (q := q) (· = n) (· = 2 * (p * q) - n)
  intro a ha
  have := reflect_weight ha
  omega

/-- The two outer coefficients are one. The first is the coefficient of the
constant term, not of degree one as printed in the list of excluded terms. -/
theorem endpoint_coeffs {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (productPolynomial p q).coeff 0 = 1 ∧
      (productPolynomial p q).coeff (2 * (p * q)) = 1 := by
  have hz : ((box p q).filter fun a ↦ weight p q a = 0) = {(0, 0)} := by
    ext a
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, ha⟩
      have hpair : a.1 = 0 ∧ a.2 = 0 := by simpa [weight, hp.ne', hq.ne'] using ha
      exact Prod.ext hpair.1 hpair.2
    · rintro rfl
      simp [mem_box, weight]
  have hzero : (productPolynomial p q).coeff 0 = 1 := by rw [coeff_product, hz, card_singleton]
  have href := coeff_reflect (p := p) (q := q) (n := 0) (Nat.zero_le _)
  rw [Nat.sub_zero] at href
  exact ⟨hzero, href.symm.trans hzero⟩

private theorem first_modEq {p q : ℕ} (hc : p.Coprime q) {a b : ℕ × ℕ}
    (h : weight p q a = weight p q b) : a.1 ≡ b.1 [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one
  have he := congrArg (fun n : ℕ ↦ n % q) h
  simpa [Nat.ModEq, weight, Nat.add_mod] using he

private theorem small_coord {p q : ℕ} (hp : 0 < p) {a : ℕ × ℕ}
    (h : weight p q a < p * q) : a.1 < q := by
  have ha : p * a.1 ≤ weight p q a := Nat.le_add_right ..
  exact (Nat.mul_lt_mul_left hp).mp (ha.trans_lt h)

private theorem small_inj {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {a b : ℕ × ℕ} (ha : weight p q a < p * q) (hb : weight p q b < p * q)
    (e : weight p q a = weight p q b) : a = b := by
  have h₁ := (first_modEq hc e).eq_of_lt_of_lt (small_coord hp ha) (small_coord hp hb)
  have h₂ : q * a.2 = q * b.2 := by simpa [weight, h₁] using e
  exact Prod.ext h₁ ((Nat.mul_right_inj hq.ne').mp h₂)

private theorem center_filter {p q : ℕ} (hq : 0 < q) (hc : p.Coprime q) :
    ((box p q).filter fun a ↦ weight p q a = p * q) = {(q, 0),(0, p)} := by
  ext a
  constructor
  · intro h
    obtain ⟨ha, he⟩ := mem_filter.mp h
    have hm : a.1 ≡ 0 [MOD q] := first_modEq hc (b := (0, p)) (by simpa [weight, mul_comm] using he)
    have hd := Nat.modEq_zero_iff_dvd.mp hm
    by_cases hzero : a.1 = 0
    · have h₂ : a.2 = p := by
        apply (Nat.mul_right_inj hq.ne').mp
        simpa [weight, hzero, mul_comm] using he
      exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext hzero h₂))
    · have h₁ := le_antisymm (mem_box.mp ha).1 (Nat.le_of_dvd (by omega) hd)
      have h₂ : a.2 = 0 := by simpa [weight, h₁, hq.ne'] using he
      exact mem_insert.mpr (Or.inl (Prod.ext h₁ h₂))
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact mem_filter.mpr ⟨mem_box.mpr (by simp), by simp [weight]⟩
    · exact mem_filter.mpr ⟨mem_box.mpr (by simp), by simp [weight, Nat.mul_comm q p]⟩

/-- The central coefficient receives exactly the two corner contributions. -/
theorem coeff_middle {p q : ℕ} (hq : 0 < q) (hc : p.Coprime q) :
    (productPolynomial p q).coeff (p * q) = 2 := by
  rw [coeff_product, center_filter hq hc]
  simp [hq.ne']

/-- Pairs that contribute a term of degree strictly below the product. -/
def lower (p q : ℕ) := (box p q).filter fun a ↦ weight p q a < p * q

/-- All the nonrepresentable natural numbers strictly below the product. -/
def gaps (p q : ℕ) : Finset ℕ := range (p * q) \ (lower p q).image (weight p q)

/-- Membership uses unrestricted nonnegative coefficients, not only a bounded search. -/
theorem mem_gaps {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) :
    n ∈ gaps p q ↔ n < p * q ∧ ¬ ∃ a b : ℕ, p * a + q * b=n := by
  simp only [gaps, mem_sdiff, mem_range, mem_image, lower, mem_filter]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn,?_⟩
    rintro ⟨a, b, he⟩
    have hw : weight p q (a, b) < p * q := he.trans_lt hn
    have h₁ := small_coord hp hw
    have h₂ : b < p := by
      apply (Nat.mul_lt_mul_left hq).mp
      simpa [mul_comm p q] using (Nat.le_add_left (q * b) (p * a)).trans_lt (he.trans_lt hn)
    exact h ⟨(a, b),⟨mem_box.mpr ⟨h₁.le, h₂.le⟩,hw⟩,he⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn,?_⟩
    rintro ⟨a, _, he⟩
    exact h ⟨a.1, a.2, he⟩

private theorem lower_twice {p q : ℕ} (hq : 0 < q) (hc : p.Coprime q) :
    2 * (lower p q).card + 2 = (p + 1) * (q + 1) := by
  let s := box p q
  let mid := p * q
  have lr := reflected_filter_card (p := p) (q := q) (· < mid) (mid < ·) (by
    intro a ha
    have := reflect_weight ha
    dsimp [mid]
    omega)
  have split₁ := card_filter_add_card_filter_not (s := s) (fun a ↦ weight p q a < mid)
  have split₂ := card_filter_add_card_filter_not
    (s := s.filter fun a ↦ ¬ weight p q a < mid) (fun a ↦ weight p q a = mid)
  have e₁ : ((s.filter fun a ↦ ¬ weight p q a < mid).filter fun a ↦ weight p q a = mid)
      = s.filter fun a ↦ weight p q a = mid := by ext a; simp; omega
  have e₂ : ((s.filter fun a ↦ ¬ weight p q a < mid).filter fun a ↦ ¬ weight p q a = mid)
      = s.filter fun a ↦ mid < weight p q a := by
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨ha, hge⟩, hne⟩
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, hgt⟩
      exact ⟨⟨ha, by omega⟩, by omega⟩
  rw [e₁, e₂] at split₂
  have center := coeff_middle hq hc
  rw [coeff_product] at center
  have size : s.card = (p + 1) * (q + 1) := by simp [s, box, mul_comm]
  change 2 * (s.filter fun a ↦ weight p q a < mid).card + 2 = _
  dsimp only [s, mid] at *
  omega

/-- The count of the strictly positive representable integers below the product,
after the two endpoints and the double middle term are accounted for. -/
theorem positive_count {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    (((lower p q).image (weight p q)).erase 0).card = (p + 1) * (q + 1) / 2 - 2 := by
  have h₀ : 0 ∈ (lower p q).image (weight p q) := by
    refine mem_image.mpr ⟨(0, 0), mem_filter.mpr ⟨mem_box.mpr (by simp), ?_⟩, ?_⟩
    · simpa [weight] using Nat.mul_pos hp hq
    · simp [weight]
  have hi : Set.InjOn (weight p q) (↑(lower p q)) := fun _ ha _ hb e ↦
    small_inj hp hq hc (mem_filter.mp ha).2 (mem_filter.mp hb).2 e
  rw [card_erase_of_mem h₀, card_image_of_injOn hi]
  have h := lower_twice hq hc
  omega

/-- Sylvester's Question 7382: the exact number of gaps, not their maximum. -/
theorem gap_count {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    (gaps p q).card = (p - 1) * (q - 1) / 2 := by
  have hsubset : (lower p q).image (weight p q) ⊆ range (p * q) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp ha).2
  have count := card_sdiff_add_card_eq_card hsubset
  have hi : Set.InjOn (weight p q) (↑(lower p q)) := fun _ ha _ hb e ↦
    small_inj hp hq hc (mem_filter.mp ha).2 (mem_filter.mp hb).2 e
  rw [card_image_of_injOn hi, card_range] at count
  change (gaps p q).card + (lower p q).card = p * q at count
  have low := lower_twice hq hc
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at count low ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at count low
  omega

/-- The nine missing integers in Sylvester's printed example. -/
theorem printed_gaps : gaps 4 7 = {1, 2, 3, 5, 6, 9, 10, 13, 17} := by decide

end

end Papers.curran_sharp_question_7382
