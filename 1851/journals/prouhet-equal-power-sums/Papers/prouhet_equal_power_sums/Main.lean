/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Eugène Prouhet, “Mémoire sur quelques relations entre les puissances
des nombres”, Comptes rendus de l'Académie des sciences 33 (1851), 225
(public domain; the published author’s extract).
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Prouhet's equal power sums

The circle of labels determines classes of positions in an arithmetic
progression, even if some term values coincide. The proof expands each
moment into products of coordinate functions on a finite digit cube.
-/

namespace Papers.prouhet_equal_power_sums

@[expose] public section

open scoped BigOperators Fin.NatCast

/-- Fixed-length base-`b` digit words, least significant digit first. -/
abbrev Word (b m : ℕ) := Fin m → Fin b

/-- The sum of the digits in the cyclic group of labels. -/
def color {b m : ℕ} [NeZero b] (x : Word b m) : Fin b := ∑ i, x i

/-- Words having a prescribed digit sum modulo the base. -/
def fiber (b m : ℕ) [NeZero b] (r : Fin b) : Finset (Word b m) :=
  Finset.univ.filter fun x ↦ color x = r

private theorem color_shift {b m : ℕ} [NeZero b] (x : Word b m) (j : Fin m) (d : Fin b) :
    color (x + Pi.single j d) = color x + d := by
  simp only [color, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single j]
  · exact Pi.single_eq_same ..
  · intro a ha
    exact Pi.single_eq_of_ne ha _

private theorem missed {m k : ℕ} (h : k < m) (p : Fin k → Fin m) : ∃ j, ∀ i, p i ≠ j := by
  by_contra! h'
  exact (Nat.not_le_of_gt h) (by simpa using Fintype.card_le_of_surjective p h')

private theorem product_balance {b m k : ℕ} [NeZero b] (h : k < m) (r s : Fin b)
    (p : Fin k → Fin m) {A : Type*} [CommSemiring A] (w : Fin m → Fin b → A) :
    (∑ x ∈ fiber b m r, ∏ i, w (p i) (x (p i))) =
      ∑ x ∈ fiber b m s, ∏ i, w (p i) (x (p i)) := by
  obtain ⟨j, hj⟩ := missed h p
  let e : Equiv.Perm (Word b m) := Equiv.addRight (Pi.single j (s - r))
  apply Finset.sum_equiv e
  · intro x
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    change color x = r ↔ color (x + Pi.single j (s - r)) = s
    rw [color_shift]
    have hrs : r + (s - r) = s := by rw [add_comm, sub_add_cancel]
    exact ⟨fun hr ↦ hr ▸ hrs, fun hx ↦ add_right_cancel (hx.trans hrs.symm)⟩
  · intro x _
    apply Finset.prod_congr rfl
    intro i _
    change _ = w (p i) (x (p i) + (Pi.single j (s - r) : Word b m) (p i))
    rw [Pi.single_eq_of_ne (hj i), add_zero]

private theorem coordinate_balance {b m k : ℕ} [NeZero b] (h : k < m)
    (r s : Fin b) {A : Type*} [CommSemiring A] (w : Fin m → Fin b → A) :
    (∑ x ∈ fiber b m r, (∑ j, w j (x j)) ^ k) =
      ∑ x ∈ fiber b m s, (∑ j, w j (x j)) ^ k := by
  simp_rw [Fintype.sum_pow]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ ↦ product_balance h r s p w)

/-- The circle starts at zero and accumulates one skip for each full turn
at every level. The zeroth scale counts the ordinary steps. -/
def circle (b m n : ℕ) [NeZero b] : Fin b := ∑ j : Fin m, ((n / b ^ (j : ℕ) : ℕ) : Fin b)

/-- The class of the ordinal position, not of its progression value. -/
def positions (b m : ℕ) [NeZero b] (r : Fin b) : Finset (Fin (b ^ m)) :=
  Finset.univ.filter fun n ↦ circle b m n.val = r

private theorem word_color {b m : ℕ} [NeZero b] (n : Fin (b ^ m)) :
    color (finFunctionFinEquiv.symm n) = circle b m n := by
  apply Finset.sum_congr rfl
  intro i _
  apply Fin.ext
  rfl

/-- Every arithmetic progression has equal moments below its digit depth. -/
theorem progression_powers {b m k : ℕ} [NeZero b] (hk : k < m) {A : Type*} [CommSemiring A]
    (a d : A) (r s : Fin b) :
    (∑ n ∈ positions b m r, (a + d * (n.val : A)) ^ k) =
      ∑ n ∈ positions b m s, (a + d * (n.val : A)) ^ k := by
  let j₀ : Fin m := ⟨0, Nat.zero_lt_of_lt hk⟩
  let w (j : Fin m) (z : Fin b) : A := (if j = j₀ then a else 0) +
    d * ((z.val * b ^ j.val : ℕ) : A)
  have hw (x : Word b m) : ∑ j, w j (x j) = a + d * ((finFunctionFinEquiv x).val : A) := by
    simp [w, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hx (u : Fin b) :
      (∑ x ∈ fiber b m u, (∑ j, w j (x j)) ^ k) =
        ∑ n ∈ positions b m u, (a + d * (n.val : A)) ^ k := by
    apply Finset.sum_equiv finFunctionFinEquiv
    · intro x
      have he : color x = circle b m (finFunctionFinEquiv x).val := by
        simpa using word_color (finFunctionFinEquiv x)
      simp [fiber, positions, he]
    · intro x _
      rw [hw]
  exact (hx r).symm.trans ((coordinate_balance hk r s w).trans (hx s))

/-- All classes have exactly the size in the first paragraph of the extract. -/
theorem positions_card (b m : ℕ) [NeZero b] (r : Fin b) :
    (positions b (m + 1) r).card = b ^ m := by
  have hc (s : Fin b) : (positions b (m + 1) s).card = (positions b (m + 1) r).card := by
    simpa using progression_powers (Nat.zero_lt_succ m) (0 : ℕ) (0 : ℕ) s r
  have H := Finset.card_eq_sum_card_fiberwise
    (f := fun n : Fin (b ^ (m + 1)) ↦ circle b (m + 1) n.val)
    (s := Finset.univ) (t := Finset.univ) (by simp)
  change (Finset.univ : Finset (Fin (b ^ (m + 1)))).card =
    ∑ s : Fin b, (positions b (m + 1) s).card at H
  simp only [Finset.card_univ, Fintype.card_fin, hc, Finset.sum_const, nsmul_eq_mul] at H
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos b) (H.symm.trans (pow_succ' b m))

/-- Each ordinal belongs to exactly one class. -/
theorem unique_class (b m : ℕ) [NeZero b] (n : Fin (b ^ m)) : ∃! r, n ∈ positions b m r := by
  refine ⟨circle b m n.val, by simp [positions], fun r hr ↦ ?_⟩
  exact (show circle b m n.val = r from by simpa [positions] using hr).symm

/-- Paragraph 2, in individual steps: crossing a multiple of b^j
uses one extra place on the circle for each positive j; j=0 always advances it. -/
theorem circle_next (b m n : ℕ) [NeZero b] :
    circle b m (n + 1) = circle b m n +
      ∑ i : Fin m, (if b ^ i.val ∣ n + 1 then 1 else 0) := by
  simp only [circle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b ^ i.val ∣ n + 1
  · simp [Nat.succ_div_of_dvd h, h]
  · simp [Nat.succ_div_of_not_dvd h, h]

/-- The circle class equals the digit sum of the ordinal, reduced modulo b. -/
theorem digit_class {b : ℕ} [NeZero b] (hb : 1 < b) (m n : ℕ) (hn : n < b ^ m) :
    circle b m n = (((b.digits n).sum : ℕ) : Fin b) := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, circle]
  | succ m ih =>
    by_cases hn0 : n = 0
    · simp [hn0, circle]
    have hsmall : n / b < b ^ m :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr (by simpa [pow_succ] using hn)
    have he := ih (n / b) hsmall
    rw [Nat.digits_eq_cons_digits_div hb hn0, List.sum_cons, Nat.cast_add, ← he]
    unfold circle
    rw [Fin.sum_univ_succ]
    have hcast : (n : Fin b) = ((n % b : ℕ) : Fin b) := by
      apply Fin.ext
      simp
    simpa [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using hcast

/-- For the ordinary decimal progression from zero, two terms are in the
same class exactly when their digit sums agree modulo 10 (paragraph 4). -/
theorem decimal_classes (m : ℕ) (x y : Fin (10 ^ m)) :
    circle 10 m x.val = circle 10 m y.val ↔
      (Nat.digits 10 x.val).sum % 10 = (Nat.digits 10 y.val).sum % 10 := by
  rw [digit_class (by decide) m x.val x.isLt, digit_class (by decide) m y.val y.isLt]
  exact Fin.ext_iff

/-- Paragraph 1's infinitely many sequences: translation gives distinct
strictly increasing integral progressions, all using the same partition. -/
theorem infinite_sequences (b m : ℕ) [NeZero b] :
    Set.Infinite {f : Fin (b ^ (m + 1)) → ℕ | StrictMono f ∧
      ∀ k < m + 1, ∀ r s, (∑ n ∈ positions b (m + 1) r, f n ^ k) =
        ∑ n ∈ positions b (m + 1) s, f n ^ k} := by
  let F (a : ℕ) (n : Fin (b ^ (m + 1))) := a + n.val
  have hi : Function.Injective F := by
    intro a c he
    exact Nat.add_right_cancel (congrFun he (⟨0, pow_pos (NeZero.pos b) _⟩ : Fin (b ^ (m + 1))))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨fun _ _ h ↦ Nat.add_lt_add_left h _, fun k hk r s ↦ by
    simpa [F] using progression_powers hk a (1:ℕ) r s⟩

/-- Terms of the printed example, numbered from one. -/
def printedGroup (r : Fin 3) : List ℕ :=
  (List.range' 1 27).filter fun n ↦ decide (circle 3 3 (n - 1) = r)

/-- All three lists, in exactly the printed order (paragraph 3). -/
theorem printed_groups :
    printedGroup 0 = [1, 6, 8, 12, 14, 16, 20, 22, 27] ∧
    printedGroup 1 = [2, 4, 9, 10, 15, 17, 21, 23, 25] ∧
    printedGroup 2 = [3, 5, 7, 11, 13, 18, 19, 24, 26] := by
  decide

/-- The linear and quadratic sums printed in paragraph 3. -/
theorem printed_moments : ∀ r : Fin 3, (printedGroup r).sum = 126 ∧
    ((printedGroup r).map fun n ↦ n ^ 2).sum = 2310 := by decide

end
end Papers.prouhet_equal_power_sums
