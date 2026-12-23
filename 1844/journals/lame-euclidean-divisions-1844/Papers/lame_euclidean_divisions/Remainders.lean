/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang

Source: Gabriel Lamé, Comptes rendus de l'Académie des sciences 19 (1844),
867–870, https://archive.org/details/comptesrendusheb19acad/page/n882 (public domain).
-/
module

public import Mathlib.Data.Nat.Fib.Basic

/-! # Lamé's positive-remainder count and extremal consecutive terms -/

@[expose] public section

namespace Papers.lame_euclidean_divisions

/-- The increasing sequence (1) on p. 868 starts at 1, 2, not at 0, 1. -/
def term (n : ℕ) : ℕ := Nat.fib (n + 2)

/-- The recurrence defining Lamé's sequence. -/
theorem term_add_two (n : ℕ) : term (n + 2) = term n + term (n + 1) := Nat.fib_add_two

/-- Lamé's sequence is strictly increasing, including its first pair. -/
theorem term_strictMono : StrictMono term := Nat.fib_add_two_strictMono

/-- Every term of the shifted Fibonacci sequence is positive. -/
theorem term_pos (n : ℕ) : 0 < term n := Nat.fib_pos.mpr (by omega)

/-- The positive remainders, in the order produced; the terminal zero is not in the list. -/
def remainders (a b : ℕ) : List ℕ :=
  if _h : 0 < b ∧ 0 < a % b then a % b :: remainders b (a % b) else []
termination_by b
decreasing_by exact Nat.mod_lt _ _h.1

/-- A division with a positive remainder contributes one entry. -/
theorem remainders_cons {a b : ℕ} (hb : 0 < b) (hr : 0 < a % b) :
    remainders a b = a % b :: remainders b (a % b) := by
  rw [remainders, dite_eq_left ⟨hb, hr⟩]

/-- The final, exact division contributes no positive remainder. -/
theorem remainders_of_mod_zero {a b : ℕ} (h : a % b = 0) : remainders a b = [] := by
  rw [remainders, dite_eq_right (by omega)]

/-- Lamé counts the divisions which yield a positive remainder (pp. 868–870). -/
def steps (a b : ℕ) : ℕ := (remainders a b).length

/-- The last positive remainder (or the initial divisor when the trace is empty) is the gcd. -/
theorem gcd_eq_last (a b : ℕ) (hb : 0 < b) : (remainders a b).getLastD b = a.gcd b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hr : a % b = 0
    · rw [remainders_of_mod_zero hr]
      change b = a.gcd b
      exact (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hr)).symm
    · have hpos : 0 < a % b := by omega
      rw [remainders_cons hb hpos, List.getLastD_cons, ih (a % b) (Nat.mod_lt _ hb) b hpos]
      simpa only [Nat.gcd_comm] using (Nat.gcd_rec b a).symm

/-- The customary loop count, including the final exact division which produces zero. -/
def loopCount (a b : ℕ) : ℕ :=
  if _h : 0 < b then loopCount b (a % b) + 1 else 0
termination_by b
decreasing_by exact Nat.mod_lt _ _h

/-- For a positive divisor the two conventions differ by exactly one division. -/
theorem loopCount_eq_steps_add_one (a b : ℕ) (hb : 0 < b) : loopCount a b = steps a b + 1 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [loopCount, dite_eq_left hb]
    by_cases hz : a % b = 0
    · rw [hz, loopCount, dite_eq_right (by decide : ¬0 < 0)]
      simp [steps, remainders_of_mod_zero hz]
    · have hr : 0 < a % b := by omega
      rw [ih (a % b) (Nat.mod_lt _ hb) b hr]
      simp [steps, remainders_cons hb hr]

/-- At any given count the consecutive terms are lower bounds for *both* initial integers. -/
theorem extremal_pair (a b : ℕ) (hb : 0 < b) (ha : b < a) :
    term (steps a b) ≤ b ∧ term (steps a b + 1) ≤ a := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hz : a % b = 0
    · have hc : steps a b = 0 := by simp [steps, remainders_of_mod_zero hz]
      rw [hc]
      change 1 ≤ b ∧ 2 ≤ a
      omega
    · have hr : 0 < a % b := by omega
      have hs : steps a b = steps b (a % b) + 1 := by simp [steps, remainders_cons hb hr]
      have hlt := Nat.mod_lt a hb
      obtain ⟨hl, hu⟩ := ih (a % b) hlt b hr hlt
      have hsum : b + a % b ≤ a := by
        have hq : 1 ≤ a / b := (Nat.one_le_div_iff hb).mpr ha.le
        have hm := Nat.mul_le_mul_left b hq
        have he := Nat.mod_add_div a b
        simp only [Nat.mul_one] at hm
        omega
      rw [hs]
      exact ⟨hu, (term_add_two _).le.trans (by omega)⟩

/-- The greatest possible positive-remainder count below the next sequence term (p. 869). -/
theorem rank_bound {a b k : ℕ} (hb : 0 < b) (ha : b < a) (hk : b < term (k + 1)) :
    steps a b ≤ k := by
  by_contra! hh
  have hf := term_strictMono.monotone (show k + 1 ≤ steps a b by omega)
  have he := (extremal_pair a b hb ha).1
  omega

/-- Each division *producing a positive remainder* for consecutive sequence terms
has quotient one. The excluded final division would instead have quotient two. -/
theorem consecutive_quotient (n : ℕ) : term (n + 2) / term (n + 1) = 1 := by
  have hr := term_add_two n
  have hlt : term n < term (n + 1) := term_strictMono (by omega)
  exact (Nat.div_eq_iff (term_pos _)).2 (by omega)

/-- On consecutive sequence terms precisely all the preceding terms occur, in reverse order. -/
theorem consecutive_trace (n : ℕ) :
    remainders (term (n + 1)) (term n) = (List.range n).reverse.map term := by
  induction n with
  | zero => exact remainders_of_mod_zero (by decide)
  | succ n ih =>
    have hmod : term (n + 2) % term (n + 1) = term n := by
      rw [term_add_two, Nat.add_mod_right, Nat.mod_eq_of_lt (term_strictMono (Nat.lt_succ_self _))]
    rw [remainders_cons (term_pos _) (by rw [hmod]; exact term_pos _), hmod, ih]
    simp [List.range_succ]

/-- This proves attainment of the rank bound, not just an asymptotic lower bound. -/
theorem consecutive_steps (n : ℕ) : steps (term (n + 1)) (term n) = n := by
  simp [steps, consecutive_trace]

/-- In a doubled interval the next quotient is one and the remainder skips the next interval.
Either endpoint is allowed, but not both at once: the exact consecutive pair is separate. -/
theorem doubled_interval {x y k : ℕ} (hyx : y < x) (hlo : term (k + 1) ≤ y)
    (hhi : x ≤ term (k + 2)) (he : x < term (k + 2) ∨ term (k + 1) < y) :
    x / y = 1 ∧ x % y < term k := by
  have hr := term_add_two k
  have hlt : term k < term (k + 1) := term_strictMono (by omega)
  have hys : 0 < y := (term_pos _).trans_le hlo
  have hq : x / y = 1 := (Nat.div_eq_iff hys).2 (by omega)
  have hmod := Nat.mod_add_div x y
  rw [hq, Nat.mul_one] at hmod
  exact ⟨hq, by omega⟩

/-- The other vacant-interval mechanism on p. 869. A quotient ≥2 skips the immediately
lower interval, or its successor; no prior assumption on other quotients is used. -/
theorem large_quotient_gap {x y k : ℕ} (hy : 0 < y) (hx : x < term (k + 3))
    (hq : 2 ≤ x / y) :
    y < term (k + 2) ∧ (y < term (k + 1) ∨ x % y < term k) := by
  have h1 := term_add_two k
  have h2 : term (k + 3) = term (k + 1) + term (k + 2) := term_add_two (k + 1)
  have hlt : term (k + 1) < term (k + 2) := term_strictMono (by omega)
  have he := Nat.mod_add_div x y
  have hm := Nat.mul_le_mul_left y hq
  have hr := Nat.mod_lt x hy
  omega

end Papers.lame_euclidean_divisions
