/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source: Arthur Cayley, "Theorems in Trigonometry and on Partitions" (1876),
second theorem, collected paper 634 (1896), p. 16. Public domain.
https://rcin.org.pl/dlibra/publication/168890/edition/142974
-/
module

public import PaperLib.Combinatorics.Enumerative.CompositionWithoutOne

/-! # Cayley's ordered partitions with all parts at least two -/

namespace Papers.cayley_trigonometry_and_partitions

@[expose] public section

open PaperLib.Enumerative

/-- Cayley's sequence counts *ordered* partitions of `n` with no part below two. -/
abbrev u (n : ℕ) : ℕ := countCompositionsWithoutOne n

/-- The canonical set counted by `u` imposes exactly the restriction on Cayley's parts. -/
theorem counted_iff {n : ℕ} (c : _root_.Composition n) :
    c ∈ compositionsWithoutOne n ↔ ∀ b ∈ c.blocks, 2 ≤ b :=
  mem_compositionsWithoutOne.trans Composition.avoidsOne_iff_forall_two_le

/-- The recurrence of the second theorem (Messenger of Mathematics 5, p. 188). -/
theorem partition_recurrence (n : ℕ) : u (n + 2) = u (n + 1) + u n :=
  countCompositionsWithoutOne_add_two n

/-- The eight terms in the displayed sequence, starting at `n = 2`. -/
theorem printed_sequence :
    [u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9] = [1, 1, 2, 3, 5, 8, 13, 21] := by
  change List.map (fun n ↦ u (n + 1)) [1, 2, 3, 4, 5, 6, 7, 8] = _
  simp only [u, countCompositionsWithoutOne_succ]
  decide

/-- The eight lists in the printed example are precisely the admissible compositions
of seven, not merely eight lists of the right total weight. -/
theorem printed_seven :
    (compositionsWithoutOne 7).image _root_.Composition.blocks =
      ({[7], [5, 2], [2, 5], [4, 3], [3, 4], [3, 2, 2], [2, 3, 2], [2, 2, 3]} :
        Finset (List ℕ)) := by
  have memImage (l : List ℕ) (hs : l.sum = 7) (h₀ : 0 ∉ l) (h₁ : 1 ∉ l) :
      l ∈ (compositionsWithoutOne 7).image _root_.Composition.blocks := by
    let c : _root_.Composition 7 :=
      ⟨l, fun {b} hb ↦ Nat.zero_lt_of_ne_zero (fun he ↦ h₀ (he ▸ hb)), hs⟩
    exact Finset.mem_image.mpr
      ⟨c, mem_compositionsWithoutOne.mpr (Composition.avoidsOne_iff.mpr h₁), rfl⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact memImage _ (by decide) (by decide) (by decide)
  · calc
      _ ≤ (compositionsWithoutOne 7).card := Finset.card_image_le
      _ = countCompositionsWithoutOne 7 := by
        rw [← Fintype.card_coe, countCompositionsWithoutOne_eq_card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_compositionsWithoutOne)
      _ = 8 := by
        change countCompositionsWithoutOne (6 + 1) = 8
        rw [countCompositionsWithoutOne_succ]
        decide
      _ = _ := by decide

end
end Papers.cayley_trigonometry_and_partitions
