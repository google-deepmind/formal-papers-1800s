/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang

Source: Gabriel Lamé, Comptes rendus de l'Académie des sciences 19 (1844),
867–870, https://archive.org/details/comptesrendusheb19acad/page/n882 (public domain).
-/
module

public import Papers.lame_euclidean_divisions.Remainders
public import Mathlib.Data.Nat.Digits.Lemmas

/-! # Four or five terms per decimal block and the strict decimal bound -/

@[expose] public section

namespace Papers.lame_euclidean_divisions

private theorem index_dvd_of_fib_dvd {m n : ℕ} (hm : 3 ≤ m) (hd : Nat.fib m ∣ Nat.fib n) :
    m ∣ n := by
  have he : Nat.fib (m.gcd n) = Nat.fib m := (Nat.fib_gcd m n).trans (Nat.gcd_eq_left hd)
  by_contra hh
  have hne : m.gcd n ≠ m := fun h => hh (h ▸ Nat.gcd_dvd_right m n)
  have hlt := lt_of_le_of_ne (Nat.gcd_le_left n (show 0 < m by omega)) hne
  have hlo := Nat.fib_mono (show m.gcd n ≤ m - 1 by omega)
  have hhi := Nat.fib_lt_fib_succ (show 2 ≤ m - 1 by omega)
  rw [show m - 1 + 1 = m by omega] at hhi
  omega

/-- The first term in a noninitial decimal block is *strictly* above its threshold.
If 10 divides a Fibonacci number, its index is divisible by 3 and 5, hence so is
`F₁₅ = 610` a divisor of that number. Its factor 61 rules out a pure power of 10. -/
theorem fib_ne_ten_pow (n k : ℕ) : Nat.fib n ≠ 10 ^ (k + 1) := by
  intro he
  have hd : 10 ∣ Nat.fib n := ⟨10 ^ k, by rw [he, pow_succ, Nat.mul_comm]⟩
  have h3 : 3 ∣ n := index_dvd_of_fib_dvd (by decide) ((by decide : Nat.fib 3 ∣ 10).trans hd)
  have h5 : 5 ∣ n := index_dvd_of_fib_dvd (by decide) ((by decide : Nat.fib 5 ∣ 10).trans hd)
  have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
  have h61 := (by decide : 61 ∣ Nat.fib 15).trans (Nat.isDvdSequence_fib 15 n h15)
  rw [he] at h61
  have hcop : Nat.Coprime 61 (10 ^ (k + 1)) := (by decide : Nat.Coprime 61 10).pow_right _
  have h1 : Nat.gcd 61 (10 ^ (k + 1)) = 1 := hcop
  rw [Nat.gcd_eq_left h61] at h1
  omega

/-- Every threshold is reached by the increasing sequence. -/
theorem exists_term_ge (x : ℕ) : ∃ n, x ≤ term n :=
  ⟨x + 3, (show x ≤ x + 5 by omega).trans (Nat.le_fib_self (by omega))⟩

/-- First index whose value reaches the threshold; it exists by elementary Fibonacci growth. -/
noncomputable def firstAt (x : ℕ) : ℕ := Nat.find (exists_term_ge x)

/-- The increasing sequence crosses each threshold only once. -/
theorem firstAt_le_iff {x n : ℕ} : firstAt x ≤ n ↔ x ≤ term n :=
  ⟨fun h => (Nat.find_spec (exists_term_ge x)).trans (term_strictMono.monotone h),
    Nat.find_min' (exists_term_ge x)⟩

/-- The left and right endpoints of the exact interval of indices of a given decimal length. -/
theorem decimal_interval (k n : ℕ) :
    (10 ^ k ≤ term n ∧ term n < 10 ^ (k + 1)) ↔
      (firstAt (10 ^ k) ≤ n ∧ n < firstAt (10 ^ (k + 1))) := by
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨firstAt_le_iff.mpr hl, lt_of_not_ge fun h => hu.not_ge (firstAt_le_iff.mp h)⟩
  · rintro ⟨hl, hu⟩
    exact ⟨firstAt_le_iff.mp hl, lt_of_not_ge fun h => hu.not_ge (firstAt_le_iff.mpr h)⟩

/-- Equivalently, the terms with exactly `k + 1` actual decimal digits form that interval. -/
theorem digit_length_iff (k n : ℕ) :
    (Nat.digits 10 (term n)).length = k + 1 ↔
      firstAt (10 ^ k) ≤ n ∧ n < firstAt (10 ^ (k + 1)) := by
  rw [← decimal_interval, ← Nat.lt_digits_length_iff (by decide : 1 < 10),
    ← Nat.digits_length_le_iff (by decide : 1 < 10)]
  omega

/-- The rational bounds for the third through sixth terms on p. 868, with denominators cleared.
Here the predecessor is below `x` and the first term is strictly above `x`. -/
theorem six_term_bounds {n x : ℕ} (hp : term (n + 1) < x) (hf : x < term (n + 2)) :
    term (n + 2) < 2 * x ∧
    (3 * x < 2 * term (n + 3) ∧ term (n + 3) < 3 * x) ∧
    (5 * x < 2 * term (n + 4) ∧ term (n + 4) < 5 * x) ∧
    (4 * x < term (n + 5) ∧ term (n + 5) < 8 * x) ∧
    (13 * x < 2 * term (n + 6) ∧ term (n + 6) < 13 * x) ∧
    (21 * x < 2 * term (n + 7) ∧ term (n + 7) < 21 * x) := by
  have h0 : term n < term (n + 1) := term_strictMono (by omega)
  have h2 := term_add_two n
  have h3 : term (n + 3) = term (n + 1) + term (n + 2) := term_add_two (n + 1)
  have h4 : term (n + 4) = term (n + 2) + term (n + 3) := term_add_two (n + 2)
  have h5 : term (n + 5) = term (n + 3) + term (n + 4) := term_add_two (n + 3)
  have h6 : term (n + 6) = term (n + 4) + term (n + 5) := term_add_two (n + 4)
  have h7 : term (n + 7) = term (n + 5) + term (n + 6) := term_add_two (n + 5)
  omega

private theorem firstAt_one : firstAt 1 = 0 :=
  Nat.le_zero.mp (firstAt_le_iff.mpr (by decide : 1 ≤ term 0))

/-- Every decimal length has precisely four or five terms of sequence (1), including the
initial block 1, 2, 3, 5, 8. The endpoints are those of `decimal_interval`. -/
theorem four_or_five (k : ℕ) :
    firstAt (10 ^ (k + 1)) = firstAt (10 ^ k) + 4 ∨
      firstAt (10 ^ (k + 1)) = firstAt (10 ^ k) + 5 := by
  cases k with
  | zero =>
    right
    have hlo : 4 < firstAt 10 := lt_of_not_ge fun h =>
      (by decide : ¬10 ≤ term 4) (firstAt_le_iff.mp h)
    have hhi : firstAt 10 ≤ 5 := firstAt_le_iff.mpr (by decide)
    simpa only [Nat.pow_zero, Nat.pow_one, firstAt_one, Nat.zero_add] using
      (show firstAt 10 = 5 by omega)
  | succ k =>
    let x := 10 ^ (k + 1)
    have hx : 10 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k + 1 by omega)
    have htwo : 2 ≤ firstAt x := by
      by_contra! hh
      have hsmall : x ≤ term 1 := firstAt_le_iff.mp (by omega)
      change x ≤ 2 at hsmall
      omega
    obtain ⟨n, hn⟩ : ∃ n, firstAt x = n + 2 := ⟨firstAt x - 2, by omega⟩
    have hp : term (n + 1) < x := lt_of_not_ge (fun h => by have := firstAt_le_iff.mpr h; omega)
    have hf : x < term (n + 2) :=
      lt_of_le_of_ne (firstAt_le_iff.mp hn.le) (Ne.symm (fib_ne_ten_pow _ k))
    obtain ⟨_, _, _, ⟨_, hfour⟩, _, ⟨hsix, _⟩⟩ := six_term_bounds hp hf
    have hlow : n + 5 < firstAt (x * 10) := lt_of_not_ge fun hh => by
      have := firstAt_le_iff.mp hh
      omega
    have hhigh : firstAt (x * 10) ≤ n + 7 := firstAt_le_iff.mpr (by omega)
    change firstAt (10 ^ (k + 1 + 1)) = firstAt x + 4 ∨ firstAt (10 ^ (k + 1 + 1)) = firstAt x + 5
    rw [pow_succ]
    change firstAt (x * 10) = firstAt x + 4 ∨ firstAt (x * 10) = firstAt x + 5
    omega

/-- The consequence for the cumulative number of terms below a power of ten (p. 868). -/
theorem firstAt_ten_pow_le (d : ℕ) : firstAt (10 ^ d) ≤ 5 * d := by
  induction d with
  | zero => simp [firstAt_one]
  | succ d ih =>
    rcases four_or_five d with h | h <;> omega

/-- The theorem announced on p. 867, with ordinary decimal digits and Lamé's strict inequality. -/
theorem lame_decimal_bound {a b : ℕ} (hb : 0 < b) (ha : b < a) :
    steps a b < 5 * (Nat.digits 10 b).length := by
  let d := (Nat.digits 10 b).length
  have hd : b < 10 ^ d := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hl := (extremal_pair a b hb ha).1
  have hs : steps a b < firstAt (10 ^ d) := lt_of_not_ge fun h => by
    have := firstAt_le_iff.mp h
    omega
  exact hs.trans_le (firstAt_ten_pow_le d)

/-- The opening warning on p. 867: half the smaller integer is not a bound for small inputs. -/
theorem old_half_bound_fails : 5 < 2 * steps 8 5 := by
  have h : steps 8 5 = 3 := consecutive_steps 3
  omega

/-- The printed example (pp. 869–870): 14 positive remainders; 15 as strict bound;
493 as the old integral estimate. Including the terminal zero would count a fifteenth division. -/
theorem printed_example :
    remainders 1597 987 = [610, 377, 233, 144, 89, 55, 34, 21, 13, 8, 5, 3, 2, 1] ∧
    steps 1597 987 = 14 ∧ loopCount 1597 987 = 15 ∧
    5 * (Nat.digits 10 987).length = 15 ∧ 987 / 2 = 493 := by
  have h := consecutive_trace 14
  change remainders 1597 987 = _ at h
  have hs : steps 1597 987 = 14 := consecutive_steps 14
  exact ⟨h.trans (by decide), hs, by rw [loopCount_eq_steps_add_one _ _ (by decide), hs],
    by decide, by decide⟩

end Papers.lame_euclidean_divisions
