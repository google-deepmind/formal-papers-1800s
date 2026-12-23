/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: G. Lamé, letter to J. Liouville on triangulating a convex polygon (1838), pp. 505–507.
-/
module

public import Papers.lame_polygon_triangulations.Cut
public import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

/-!
# Bridge to the polygon model in the released library

The map simply forgets the upper bounds on the vertex labels. It preserves the *entire chord
set*, rather than just its cardinality. Thus the cutting maps concern precisely the library's
maximal noncrossing systems on the finite, cyclically labelled polygon.
-/

@[expose] public section

namespace Papers.lame_polygon_triangulations

open TauCeti.Polygon

/-- The actual pair of labels on a polygon chord. -/
def labels {n : ℕ} (d : Fin n × Fin n) : Pair := (d.1.val, d.2.val)

/-- Embed a finite-endpoint diagonal into its integer vertex labels. -/
def emb (n : ℕ) : (Fin n × Fin n) ↪ Pair :=
  ⟨labels, fun _ _ h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩

theorem good_labels {n : ℕ} (d : Fin n × Fin n) : Good n (labels d) ↔ IsDiagonal n d := by
  simp [Good, labels, isDiagonal_iff, d.2.isLt]

theorem cross_labels {n : ℕ} (d e : Fin n × Fin n) :
    Cross (labels d) (labels e) ↔ Crosses d e := by
  rw [crosses_iff]
  rfl

theorem realization {n : ℕ} {d : Pair} (g : Good n d) :
    ∃ e : Fin n × Fin n, labels e = d :=
  ⟨(⟨d.1, by have := g.1; have := g.2.1; omega⟩, ⟨d.2, g.2.1⟩), rfl⟩

theorem mem_coords {n : ℕ} {s : Finset (Fin n × Fin n)} {x : Pair} :
    x ∈ s.map (emb n) ↔ ∃ d ∈ s, labels d = x := Finset.mem_map

theorem complete_map_iff {n : ℕ} (s : Finset (Fin n × Fin n)) :
    Complete n (s.map (emb n)) ↔ IsTriangulation n s := by
  rw [isTriangulation_iff]
  have map_mem (d : Fin n × Fin n) : labels d ∈ s.map (emb n) ↔ d ∈ s := Finset.mem_map' (emb n)
  constructor
  · intro h
    refine ⟨fun d hd ↦ (good_labels d).mp ((h _).mp ((map_mem d).mpr hd)).1,
      fun d hd e he ↦ ?_, fun d gd hd ↦ ?_⟩
    · exact fun c ↦ ((h _).mp ((map_mem d).mpr hd)).2 _ ((map_mem e).mpr he)
        ((cross_labels _ _).mpr c)
    · by_contra! no
      apply hd
      apply (map_mem d).mp
      apply (h _).mpr
      refine ⟨(good_labels d).mpr gd, ?_⟩
      intro y hy c
      obtain ⟨e, he, rfl⟩ := mem_coords.mp hy
      exact no e he ((cross_labels _ _).mp c)
  · rintro ⟨allGood, compatible, maximal⟩ x
    constructor
    · intro hx
      obtain ⟨d, hd, rfl⟩ := mem_coords.mp hx
      refine ⟨(good_labels d).mpr (allGood d hd), ?_⟩
      intro y hy c
      obtain ⟨e, he, rfl⟩ := mem_coords.mp hy
      exact compatible d hd e he ((cross_labels _ _).mp c)
    · rintro ⟨g, h⟩
      obtain ⟨d, rfl⟩ := realization g
      apply (map_mem d).mpr
      by_contra hd
      obtain ⟨e, he, c⟩ := maximal d ((good_labels _).mp g) hd
      exact h _ ((map_mem e).mpr he) ((cross_labels _ _).mpr c)

/-- Restore the finite upper bounds without changing the labelled chord set. -/
def pull {n : ℕ} (s : Tri n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun d ↦ labels d ∈ s.val

theorem map_pull {n : ℕ} (s : Tri n) : (pull s).map (emb n) = s.val := by
  ext d
  rw [mem_coords]
  constructor
  · rintro ⟨e, he, rfl⟩
    simpa [pull] using he
  · intro hd
    obtain ⟨e, he⟩ := realization ((s.property _).mp hd).1
    exact ⟨e, by simpa [pull, he] using hd, he⟩

/-- An explicit identity-on-vertex-labels equivalence with the canonical released carrier. -/
def geometryEquiv (n : ℕ) : ↥(triangulations n) ≃ Tri n where
  toFun T := ⟨T.val.map (emb n), (complete_map_iff _).mpr (mem_triangulations.mp T.property)⟩
  invFun s := ⟨pull s, mem_triangulations.mpr ((complete_map_iff _).mp (by
    rw [map_pull]
    exact s.property))⟩
  left_inv T := by
    apply Subtype.ext
    ext d
    change d ∈ Finset.univ.filter (fun x ↦ labels x ∈ T.val.map (emb n)) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_map' (emb n)
  right_inv s := Subtype.ext (map_pull s)

noncomputable instance (n : ℕ) : Fintype (Tri n) :=
  Fintype.ofEquiv ↥(triangulations n) (geometryEquiv n)

/-- Lamé's number of triangulations of an `n`-gon, without identifying rotations or reflections. -/
noncomputable def P (n : ℕ) : ℕ := Fintype.card (Tri n)

/-- The coordinate bridge preserves actual sets, hence also the canonical count. -/
theorem P_eq_canonical (n : ℕ) : P n = (triangulations n).card := by
  rw [P, ← Fintype.card_congr (geometryEquiv n), Fintype.card_coe]

/-- Existing canonical root-edge decomposition, used for §I of the letter. -/
theorem side_recurrence (m : ℕ) :
    P (m + 3) = ∑ k : Fin (m + 1), P (k.val + 2) * P (m - k.val + 2) := by
  simp only [P_eq_canonical, show m + 3 = (m + 1) + 2 by omega,
    card_triangulations_eq_catalan, catalan_succ]

end Papers.lame_polygon_triangulations
