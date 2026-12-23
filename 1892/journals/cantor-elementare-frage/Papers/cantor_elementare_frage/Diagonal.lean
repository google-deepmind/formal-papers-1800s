/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Georg Cantor, "Ueber eine elementare Frage der Mannigfaltigkeitslehre",
Jahresbericht der Deutschen Mathematiker-Vereinigung 1 (1890–91; printed 1892),
75–78. Public domain. https://gdz.sub.uni-goettingen.de/id/PPN37721857X_0001
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Cantor on binary sequences and binary-valued functions -/

namespace Papers.cantor_elementare_frage

@[expose] public section

universe u
open Set

/-- The printed words on p. 76: constant m, constant w, and alternating m,w.
Comparing the first two coordinates already distinguishes all three. -/
theorem printed_words :
    let m : ℕ → Bool := fun _ ↦ false;
    let w : ℕ → Bool := fun _ ↦ true;
    let alt : ℕ → Bool := fun n ↦ n % 2 == 1;
    m ≠ w ∧ m ≠ alt ∧ w ≠ alt := by
  refine ⟨fun h ↦ Bool.false_ne_true (congrFun h 0), ?_, ?_⟩
  · exact fun h ↦ Bool.false_ne_true (congrFun h 1)
  · exact fun h ↦ Bool.false_ne_true (congrFun h 0).symm

/-- Given rows of two symbols, interchange the two symbols along their diagonal.
For natural-number rows this is the word denoted by E₀ on p. 76. -/
def antiDiagonal {L : Type*} (row : L → L → Bool) (i : L) : Bool := !(row i i)

/-- The disagreement with a proposed row occurs at its own index. -/
theorem diagonal_disagrees {L : Type*} (row : L → L → Bool) (i : L) :
    antiDiagonal row i ≠ row i i := by
  cases h : row i i <;> simp [antiDiagonal, h]

/-- Cantor's rule determines the missing word uniquely *among words satisfying
the diagonal rule*, not uniquely among all words missing from the list. -/
theorem diagonal_unique {L : Type*} (row : L → L → Bool) :
    ∃! g : L → Bool, ∀ i, g i ≠ row i i := by
  refine ⟨antiDiagonal row, diagonal_disagrees row, ?_⟩
  intro g hg
  funext i
  specialize hg i
  cases r : row i i <;> cases s : g i <;> simp_all [antiDiagonal]

/-- The quoted proposition on p. 76, with natural indices beginning at zero.
No enumeration, even one allowing repetitions, contains all the binary sequences. -/
theorem binary_sequence_omitted (row : ℕ → ℕ → Bool) :
    ∃ g : ℕ → Bool, ∀ n, g ≠ row n :=
  ⟨antiDiagonal row, fun n h ↦ diagonal_disagrees row n (congrFun h n)⟩

/-- With the paper's convention φ(x,z), z is a parameter: the omitted
function is not *any column*. This does not assume that the columns are distinct. -/
theorem column_omitted {L : Type*} (φ : L → L → Bool) :
    ∃ g : L → Bool, (∀ x, g x ≠ φ x x) ∧ ∀ z, g ≠ (fun x ↦ φ x z) := by
  let row (z x : L) := φ x z
  exact ⟨antiDiagonal row, diagonal_disagrees row,
    fun z hz ↦ diagonal_disagrees row z (congrFun hz z)⟩

/-- The singleton-marker functions of p. 77 take the value one exactly once. -/
noncomputable def marker {L : Type*} (a x : L) : Bool := by
  classical exact decide (x = a)

theorem marker_eq_true_iff {L : Type*} (a x : L) : marker a x = true ↔ x = a := by
  classical simp [marker]

theorem marker_injective (L : Type*) : Function.Injective (marker (L := L)) := by
  intro a b h
  apply (marker_eq_true_iff b a).mp
  rw [← congrFun h a]
  exact (marker_eq_true_iff a a).mpr rfl

/-- Characterize the precise equinumerous subset, not just some injection. -/
theorem range_marker (L : Type*) :
    range (marker (L := L)) = {f | ∃! x, f x = true} := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (marker_eq_true_iff a a).mpr rfl, fun x hx ↦ (marker_eq_true_iff a x).mp hx⟩
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, funext fun x ↦ ?_⟩
    by_cases h : x = a
    · subst x
      rw [ha]
      exact (marker_eq_true_iff a a).mpr rfl
    · have hm : marker a x ≠ true := fun hx ↦ h ((marker_eq_true_iff a x).mp hx)
      have hf : f x ≠ true := fun hx ↦ h (hu x hx)
      cases e : marker a x <;> cases d : f x <;> simp_all

/-- The subset where exactly one coordinate is one is in bijection with L. -/
noncomputable def singletonEquiv (L : Type*) : L ≃ {f : L → Bool // ∃! x, f x = true} :=
  (Equiv.ofInjective _ (marker_injective L)).trans (Set.equivOfEq (range_marker L))

/-- Strict growth follows from the two halves of Cantor's proof: the
singleton-marker injection and the explicitly omitted diagonal function. -/
theorem binary_cardinal_gt (L : Type u) : Cardinal.mk L < Cardinal.mk (L → Bool) := by
  refine lt_of_le_of_ne (Cardinal.mk_le_of_injective (marker_injective L)) ?_
  intro h
  obtain ⟨e⟩ := Cardinal.eq.mp h
  obtain ⟨g, _, hg⟩ := column_omitted (fun x z ↦ e z x)
  obtain ⟨z, hz⟩ := e.surjective g
  exact hg z hz.symm

/-- The printed example uses the real closed unit interval (not the whole real line). -/
theorem unit_interval_example :
    Cardinal.mk (Icc (0 : ℝ) 1) < Cardinal.mk (Icc (0 : ℝ) 1 → Bool) :=
  binary_cardinal_gt _

/-- There is a larger cardinal for every cardinal in a fixed universe. -/
theorem no_greatest_cardinal (κ : Cardinal.{u}) : ∃ μ : Cardinal.{u}, κ < μ := by
  simpa using (show ∃ μ : Cardinal.{u}, Cardinal.mk κ.out < μ from
    ⟨_, binary_cardinal_gt κ.out⟩)

/-- Earlier result recalled on p. 75: every list of reals misses a point in any
nondegenerate open interval. This contextual statement uses Baire's theorem;
the binary-sequence proof above does not depend on the reals. -/
theorem real_interval_omitted {a b : ℝ} (hab : a < b) (v : ℕ → ℝ) :
    ∃ x ∈ Ioo a b, x ∉ range v := by
  have hd : Dense (⋂ n, ({v n} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun n ↦ isOpen_compl_singleton)
      (fun n ↦ dense_compl_singleton (v n))
  obtain ⟨x, hx, habx⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  refine ⟨x, habx, ?_⟩
  rintro ⟨i, rfl⟩
  exact (mem_iInter.mp hx i) rfl

/-- Closing reference to the 1883 work: the cardinals of each fixed universe
are well-ordered by their size, rather than a set of *all* cardinals. -/
theorem cardinals_well_ordered : IsWellOrder Cardinal.{u} (· < ·) := inferInstance

/-- The least cardinal strictly above a given one, as recalled on p. 78. -/
theorem least_greater_cardinal (κ : Cardinal.{u}) :
    IsLeast {μ : Cardinal.{u} | κ < μ} (Order.succ κ) :=
  ⟨Order.lt_succ κ, fun _ h ↦ Order.succ_le_of_lt h⟩

/-- For a nonempty small indexed family (in particular for an endlessly
increasing sequence), the least strict upper cardinal is the supremum of the
successors. This need not be the successor of the supremum. -/
theorem least_greater_family {I : Type u} [Nonempty I] (c : I → Cardinal.{u}) :
    IsLeast {μ : Cardinal.{u} | ∀ i, c i < μ} (⨆ i, Order.succ (c i)) := by
  constructor
  · exact fun i ↦ (Order.lt_succ (c i)).trans_le (le_ciSup Cardinal.bddAbove_of_small i)
  · exact fun _ h ↦ ciSup_le fun i ↦ Order.succ_le_of_lt (h i)

end

end Papers.cantor_elementare_frage
