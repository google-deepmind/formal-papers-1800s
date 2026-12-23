/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: G. Lamé, letter to J. Liouville on triangulating a convex polygon (1838), pp. 505–507.
-/
module

public import Papers.lame_polygon_triangulations.Coordinates
public import Mathlib.Data.Finset.Card

/-!
# The bijection at a marked internal diagonal

The two complementary triangulations are obtained by restricting the actual diagonals. Joining
lifts both pieces by increasing vertex embeddings and reinstates the cut. The inverse laws are
finite-set equalities, not nonconstructive equivalences obtained by comparing cardinalities.
-/

@[expose] public section

namespace Papers.lame_polygon_triangulations

theorem complete_of_join {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : i ≤ b)
    {s t : Finset Pair} (hs : Complete (a + 2) s) (ht : Complete (b + 2) t) :
    Complete (a + b + 2) (joinAt i a s t) := by
  intro d
  constructor
  · intro h
    rcases mem_joinAt.mp h with rfl | ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · refine ⟨good_chord ha hb hi, ?_⟩
      intro e he
      rcases mem_joinAt.mp he with rfl | ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · simp [Cross]
      · exact fun hc ↦ (good_inside hi ((hs _).mp hu).1).2.2 ((cross_comm _ _).mp hc)
      · exact fun hc ↦ (good_outside hi ((ht _).mp hv).1).2.2 ((cross_comm _ _).mp hc)
    · obtain ⟨gu, hu'⟩ := (hs _).mp hu
      refine ⟨(good_inside hi gu).1, ?_⟩
      intro e he
      rcases mem_joinAt.mp he with rfl | ⟨u', hu'', rfl⟩ | ⟨v, hv, rfl⟩
      · exact (good_inside hi gu).2.2
      · exact fun hc ↦ hu' u' hu'' (cross_inside.mp hc)
      · exact (parts_separate (i := i) gu ((ht _).mp hv).1).2
    · obtain ⟨gv, hv'⟩ := (ht _).mp hv
      refine ⟨(good_outside hi gv).1, ?_⟩
      intro e he
      rcases mem_joinAt.mp he with rfl | ⟨u, hu, rfl⟩ | ⟨v', hv'', rfl⟩
      · exact (good_outside hi gv).2.2
      · exact fun hc ↦ (parts_separate (i := i) ((hs _).mp hu).1 gv).2 ((cross_comm _ _).mp hc)
      · exact fun hc ↦ hv' v' hv'' (cross_outside.mp hc)
  · rintro ⟨gd, hd⟩
    by_cases eq : d = chord i a
    · exact mem_joinAt.mpr (Or.inl eq)
    have hc := hd (chord i a) (mem_joinAt.mpr (Or.inl rfl))
    rcases classify_chord hi gd eq hc with ⟨u, gu, rfl⟩ | ⟨v, gv, rfl⟩
    · apply mem_joinAt.mpr
      exact Or.inr (Or.inl ⟨u, (hs _).mpr ⟨gu, fun y hy c ↦
        hd _ (mem_joinAt.mpr (Or.inr (Or.inl ⟨y, hy, rfl⟩))) (cross_inside.mpr c)⟩, rfl⟩)
    · apply mem_joinAt.mpr
      exact Or.inr (Or.inr ⟨v, (ht _).mpr ⟨gv, fun y hy c ↦
        hd _ (mem_joinAt.mpr (Or.inr (Or.inr ⟨y, hy, rfl⟩))) (cross_outside.mpr c)⟩, rfl⟩)

theorem complete_restrict_inside {a b i : ℕ} (hi : i ≤ b) {s : Finset Pair}
    (h : Complete (a + b + 2) s) (cut : chord i a ∈ s) :
    Complete (a + 2) (restrictTo (a + 2) (inside i) s) := by
  intro u
  rw [mem_restrictTo]
  constructor
  · rintro ⟨gu, hu⟩
    exact ⟨gu, fun v hv cross ↦ ((h _).mp hu).2 _ (mem_restrictTo.mp hv).2
      (cross_inside.mpr cross)⟩
  · rintro ⟨gu, hu⟩
    refine ⟨gu, (h _).mpr ⟨(good_inside hi gu).1, ?_⟩⟩
    intro y hy
    by_cases eq : y = chord i a
    · subst y
      exact (good_inside hi gu).2.2
    obtain ⟨gy, cy⟩ := (h _).mp hy
    rcases classify_chord hi gy eq (cy _ cut) with ⟨v, gv, rfl⟩ | ⟨v, gv, rfl⟩
    · exact fun c ↦ hu v (mem_restrictTo.mpr ⟨gv, hy⟩) (cross_inside.mp c)
    · exact (parts_separate (i := i) gu gv).2

theorem complete_restrict_outside {a b i : ℕ} (hi : i ≤ b) {s : Finset Pair}
    (h : Complete (a + b + 2) s) (cut : chord i a ∈ s) :
    Complete (b + 2) (restrictTo (b + 2) (outside i a) s) := by
  intro v
  rw [mem_restrictTo]
  constructor
  · rintro ⟨gv, hv⟩
    exact ⟨gv, fun u hu cross ↦ ((h _).mp hv).2 _ (mem_restrictTo.mp hu).2
      (cross_outside.mpr cross)⟩
  · rintro ⟨gv, hv⟩
    refine ⟨gv, (h _).mpr ⟨(good_outside hi gv).1, ?_⟩⟩
    intro y hy
    by_cases eq : y = chord i a
    · subst y
      exact (good_outside hi gv).2.2
    obtain ⟨gy, cy⟩ := (h _).mp hy
    rcases classify_chord hi gy eq (cy _ cut) with ⟨u, gu, rfl⟩ | ⟨u, gu, rfl⟩
    · exact fun c ↦ (parts_separate (i := i) gu gv).2 ((cross_comm _ _).mp c)
    · exact fun c ↦ hv u (mem_restrictTo.mpr ⟨gu, hy⟩) (cross_outside.mp c)

theorem join_restrict {a b i : ℕ} (hi : i ≤ b) {s : Finset Pair}
    (h : Complete (a + b + 2) s) (cut : chord i a ∈ s) :
    joinAt i a (restrictTo (a + 2) (inside i) s) (restrictTo (b + 2) (outside i a) s) = s := by
  ext d
  rw [mem_joinAt]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact cut
    · exact (mem_restrictTo.mp hu).2
    · exact (mem_restrictTo.mp hu).2
  · intro hd
    by_cases eq : d = chord i a
    · exact Or.inl eq
    obtain ⟨gd, cd⟩ := (h _).mp hd
    rcases classify_chord hi gd eq (cd _ cut) with ⟨u, gu, rfl⟩ | ⟨v, gv, rfl⟩
    · exact Or.inr (Or.inl ⟨u, mem_restrictTo.mpr ⟨gu, hd⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨v, mem_restrictTo.mpr ⟨gv, hd⟩, rfl⟩)

theorem restrict_join_inside {a b i : ℕ} (hi : i ≤ b) {s t : Finset Pair}
    (hs : Complete (a + 2) s) (ht : Complete (b + 2) t) :
    restrictTo (a + 2) (inside i) (joinAt i a s t) = s := by
  ext u
  rw [mem_restrictTo, mem_joinAt]
  constructor
  · rintro ⟨gu, h⟩
    rcases h with h | ⟨x, hx, he⟩ | ⟨v, hv, he⟩
    · exact ((good_inside hi gu).2.1 h).elim
    · exact (inside_injective i he) ▸ hx
    · exact ((parts_separate (i := i) gu ((ht _).mp hv).1).1 he.symm).elim
  · intro hu
    exact ⟨((hs _).mp hu).1, Or.inr (Or.inl ⟨u, hu, rfl⟩)⟩

theorem restrict_join_outside {a b i : ℕ} (hi : i ≤ b) {s t : Finset Pair}
    (hs : Complete (a + 2) s) (ht : Complete (b + 2) t) :
    restrictTo (b + 2) (outside i a) (joinAt i a s t) = t := by
  ext v
  rw [mem_restrictTo, mem_joinAt]
  constructor
  · rintro ⟨gv, h⟩
    rcases h with h | ⟨u, hu, he⟩ | ⟨x, hx, he⟩
    · exact ((good_outside hi gv).2.1 h).elim
    · exact ((parts_separate (i := i) ((hs _).mp hu).1 gv).1 he).elim
    · exact (outside_injective i a he) ▸ hx
  · intro hv
    exact ⟨((ht _).mp hv).1, Or.inr (Or.inr ⟨v, hv, rfl⟩)⟩

/-- Triangulations containing the given geometric diagonal are equivalent to independently
triangulating the two complementary polygons, including the first and final vertex cases. -/
def cutEquiv {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : i ≤ b) :
    {T : Tri (a + b + 2) // chord i a ∈ T.val} ≃ Tri (a + 2) × Tri (b + 2) where
  toFun T := (⟨_, complete_restrict_inside hi T.val.property T.property⟩,
    ⟨_, complete_restrict_outside hi T.val.property T.property⟩)
  invFun pair := ⟨⟨_, complete_of_join ha hb hi pair.1.property pair.2.property⟩,
    mem_joinAt.mpr (Or.inl rfl)⟩
  left_inv T := Subtype.ext (Subtype.ext (join_restrict hi T.val.property T.property))
  right_inv pair := Prod.ext
    (Subtype.ext (restrict_join_inside hi pair.1.property pair.2.property))
    (Subtype.ext (restrict_join_outside hi pair.1.property pair.2.property))

/-- Joining adds the one common diagonal to two disjoint sets of active chords. -/
theorem card_joinAt {a b i : ℕ} (hi : i ≤ b) {s t : Finset Pair}
    (hs : Complete (a + 2) s) (ht : Complete (b + 2) t) :
    (joinAt i a s t).card = s.card + t.card + 1 := by
  have dis : Disjoint (s.image (inside i)) (t.image (outside i a)) := by
    rw [Finset.disjoint_left]
    intro d h₁ h₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h₂
    exact (parts_separate (i := i) ((hs _).mp hx).1 ((ht _).mp hy).1).1 he.symm
  have hcut : chord i a ∉ s.image (inside i) ∪ t.image (outside i a) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact (good_inside hi ((hs _).mp hx).1).2.1 he
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact (good_outside hi ((ht _).mp hy).1).2.1 he
  rw [joinAt, Finset.card_insert_of_notMem hcut, Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (inside_injective i),
    Finset.card_image_of_injective _ (outside_injective i a)]

/-- For any valid diagonal, the parameters are its two numbers of skipped vertices and its
initial vertex; no orientation or label is quotiented out. -/
theorem coordinate_parameters {n : ℕ} {d : Pair} (hd : Good n d) :
    ∃ a b i, 0 < a ∧ 0 < b ∧ i ≤ b ∧ n = a + b + 2 ∧ d = chord i a := by
  rcases d with ⟨x, y⟩
  refine ⟨y - x - 1, n - (y - x - 1) - 2, x, ?_⟩
  simp only [Good] at hd
  simp only [chord, Prod.mk.injEq, true_and]
  omega

/-- Every triangulation of a labelled convex polygon has exactly `n - 3` active diagonals,
proved by cutting one of its actual diagonals, not by a cardinality-only representation. -/
theorem card_active (n : ℕ) (T : Tri n) : T.val.card = n - 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 3
    · have empty : T.val = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have h := ((T.property d).mp hd).1
        simp only [Good] at h
        omega
      simp [empty, Nat.sub_eq_zero_of_le small]
    · obtain ⟨d, hd⟩ : T.val.Nonempty := by
        apply Finset.ne_empty_iff_nonempty.mp
        intro h
        have g : Good n (0, 2) := by simp only [Good]; omega
        have mem := (T.property (0, 2)).mpr ⟨g, fun e he ↦ (Finset.notMem_empty e (h ▸ he)).elim⟩
        simp only [h, Finset.notMem_empty] at mem
      obtain ⟨a, b, i, ha, hb, hi, rfl, rfl⟩ := coordinate_parameters ((T.property d).mp hd).1
      have A := complete_restrict_inside hi T.property hd
      have B := complete_restrict_outside hi T.property hd
      have H := card_joinAt hi A B
      rw [join_restrict hi T.property hd] at H
      have L := ih (a + 2) (by omega) ⟨_, A⟩
      have R := ih (b + 2) (by omega) ⟨_, B⟩
      change (restrictTo (a + 2) (inside i) T.val).card = _ at L
      change (restrictTo (b + 2) (outside i a) T.val).card = _ at R
      omega

/-- The side-incidence count in §II: boundary edges occur once and internal diagonals twice.
The resulting total is three times the number of triangles in a triangulated convex polygon. -/
theorem side_incidence_total (n : ℕ) (hn : 3 ≤ n) (T : Tri n) :
    n + 2 * T.val.card = 3 * (n - 2) := by
  rw [card_active]
  omega

end Papers.lame_polygon_triangulations
