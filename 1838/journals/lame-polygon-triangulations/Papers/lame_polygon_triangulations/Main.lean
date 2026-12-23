/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: G. Lamé, letter to J. Liouville on triangulating a convex polygon (1838), pp. 505–507.
-/
module

public import Papers.lame_polygon_triangulations.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Ring

/-!
# Lamé's two counts of triangulations

The first equivalence counts incidences by the triangulation or by its marked diagonal.
Length and initial vertex index classify each labelled diagonal exactly once. The cutting
equivalence then supplies the product in each fibre. Exchanging the two sides of the chord
gives the sum over both endpoints, and cancelling the two boundary terms of §I proves §III.
-/

@[expose] public section

namespace Papers.lame_polygon_triangulations

/-- A triangulation with a marked diagonal, viewed in the opposite order. -/
def flagEquiv (n : ℕ) :
    ((T : Tri n) × ↥T.val) ≃ ((d : ↥(choices n)) × {T : Tri n // d.val ∈ T.val}) where
  toFun x := ⟨⟨x.snd.val, mem_choices.mpr ((x.fst.property _).mp x.snd.property).1⟩,
    ⟨x.fst, x.snd.property⟩⟩
  invFun x := ⟨x.snd.val, ⟨x.fst.val, x.snd.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Classify diagonals by the number of inner-arc vertices minus one and their actual
first endpoint. The outside subpolygon has `m-k+1` interior arc vertices. -/
abbrev Parameters (m : ℕ) := (k : Fin (m + 1)) × Fin (m - k.val + 2)

/-- Recover the actual diagonal from its length and initial vertex. -/
def ofParameter {m : ℕ} (p : Parameters m) : ↥(choices (m + 4)) :=
  ⟨chord p.snd.val (p.fst.val + 1), mem_choices.mpr (by
    simp only [Good, chord]
    have h := p.fst.isLt
    have h' := p.snd.isLt
    omega)⟩

private theorem ofParameter_bijective (m : ℕ) : Function.Bijective (ofParameter (m := m)) := by
  constructor
  · rintro ⟨k, i⟩ ⟨l, j⟩ eq
    have e := congrArg Subtype.val eq
    have h₁ : i.val = j.val := congrArg Prod.fst e
    have h₂ : i.val + (k.val + 1) + 1 = j.val + (l.val + 1) + 1 := congrArg Prod.snd e
    obtain rfl : k = l := Fin.ext (by omega)
    obtain rfl : i = j := Fin.ext h₁
    rfl
  · rintro ⟨⟨x, y⟩, hd⟩
    have g := mem_choices.mp hd
    simp only [Good] at g
    refine ⟨⟨⟨y - x - 2, by omega⟩, ⟨x, by change x < m - (y - x - 2) + 2; omega⟩⟩,
      Subtype.ext ?_⟩
    simp only [ofParameter, chord, Prod.mk.injEq, true_and]
    omega

/-- Product count for one fixed geometric diagonal, obtained from the explicit cutting inverse. -/
theorem fixed_fibre (m : ℕ) (p : Parameters m) :
    Fintype.card {T : Tri (m + 4) // (ofParameter p).val ∈ T.val} =
      P (p.fst.val + 3) * P (m - p.fst.val + 3) := by
  obtain ⟨k, i⟩ := p
  change Fintype.card {T : Tri (m + 4) // chord i.val (k.val + 1) ∈ T.val} = _
  rw [show m + 4 = (k.val + 1) + (m - k.val + 1) + 2 by have := k.isLt; omega]
  rw [Fintype.card_congr (cutEquiv (a := k.val + 1) (b := m - k.val + 1) (i := i.val)
    (by omega) (by omega) (by have := i.isLt; omega)), Fintype.card_prod]
  rfl

/-- For a fixed starting vertex, traverse the polygon in cyclic order. When the other endpoint
passes vertex zero, store the same *unordered* chord with its lower endpoint first. -/
def atVertex {m : ℕ} (v : Fin (m + 4)) (k : Fin (m + 1)) : Parameters m :=
  if h : v.val + k.val + 2 < m + 4 then ⟨k, ⟨v.val, by have := k.isLt; omega⟩⟩
  else ⟨⟨m - k.val, by omega⟩,
    ⟨v.val + k.val + 2 - (m + 4), by
      change v.val + k.val + 2 - (m + 4) < m - (m - k.val) + 2
      have := k.isLt
      have := v.isLt
      omega⟩⟩

/-- Read both actual endpoints of the cyclically enumerated chord. -/
theorem vertex_coords {m : ℕ} (v : Fin (m + 4)) (k : Fin (m + 1)) :
    (ofParameter (atVertex v k)).val =
      if v.val + k.val + 2 < m + 4 then (v.val, v.val + k.val + 2)
      else (v.val + k.val + 2 - (m + 4), v.val) := by
  by_cases h : v.val + k.val + 2 < m + 4
  · rw [ite_eq_left h]
    unfold atVertex
    rw [dite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    unfold atVertex
    rw [dite_eq_right h]
    apply Prod.ext
    · rfl
    · change v.val + k.val + 2 - (m + 4) + (m - k.val + 1) + 1 = v.val
      have := k.isLt
      omega

/-- Cyclic distance (less the two boundary positions), measured from a specified endpoint. -/
def fromVertex (m v : ℕ) (d : Pair) : ℕ :=
  if d.1 = v then d.2 - d.1 - 2 else m + 4 + d.1 - d.2 - 2

/-- All, and exactly, the diagonals incident to a fixed vertex. The inverse uses the actual
cyclic distance to the other endpoint, so chords of the same length are not identified. -/
def incidentEquiv (m : ℕ) (v : Fin (m + 4)) :
    Fin (m + 1) ≃ {d : ↥(choices (m + 4)) // d.val.1 = v.val ∨ d.val.2 = v.val} where
  toFun k := ⟨ofParameter (atVertex v k), by
    rw [vertex_coords]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  invFun d := ⟨fromVertex m v.val d.val.val, by
    have gd := mem_choices.mp d.val.property
    have hd := d.property
    simp only [Good] at gd
    simp only [fromVertex]
    split <;> omega⟩
  left_inv k := by
    apply Fin.ext
    change fromVertex m v.val (ofParameter (atVertex v k)).val = k.val
    rw [vertex_coords]
    have hk := k.isLt
    have hv := v.isLt
    by_cases h : v.val + k.val + 2 < m + 4
    · rw [ite_eq_left h]
      unfold fromVertex
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right h]
      have ne : v.val + k.val + 2 - (m + 4) ≠ v.val := by omega
      simp only [fromVertex, ite_eq_right ne]
      omega
  right_inv d := by
    rcases d with ⟨⟨⟨x, y⟩, good⟩, ends⟩
    apply Subtype.ext
    apply Subtype.ext
    have g := mem_choices.mp good
    simp only [Good] at g
    change x = v.val ∨ y = v.val at ends
    change (ofParameter (atVertex v ⟨fromVertex m v.val (x, y), _⟩)).val = (x, y)
    rw [vertex_coords]
    change (if v.val + fromVertex m v.val (x, y) + 2 < m + 4
      then (v.val, v.val + fromVertex m v.val (x, y) + 2)
      else (v.val + fromVertex m v.val (x, y) + 2 - (m + 4), v.val)) = (x, y)
    rcases ends with hx | hy
    · have h : fromVertex m v.val (x, y) = y - x - 2 := ite_eq_left hx
      rw [h, ite_eq_left (by omega), Prod.mk.injEq]
      constructor <;> omega
    · have ne : x ≠ v.val := by omega
      have h : fromVertex m v.val (x, y) = m + 4 + x - y - 2 := ite_eq_right ne
      rw [h, ite_eq_right (by omega), Prod.mk.injEq]
      constructor <;> omega

/-- The individual group size in the first paragraph of §II, vertex by vertex. It depends
only on cyclic distance, even when the closing edge falls between the two endpoints. -/
theorem fixed_vertex_fibre (m : ℕ) (v : Fin (m + 4)) (k : Fin (m + 1)) :
    Fintype.card {T : Tri (m + 4) // ((incidentEquiv m v k).val).val ∈ T.val} =
      P (k.val + 3) * P (m - k.val + 3) := by
  change Fintype.card {T : Tri (m + 4) // (ofParameter (atVertex v k)).val ∈ T.val} = _
  rw [fixed_fibre]
  have h := k.isLt
  by_cases wrap : v.val + k.val + 2 < m + 4
  · simp [atVertex, wrap]
  · simp [atVertex, wrap, Nat.sub_sub_self (by omega : k.val ≤ m), Nat.mul_comm]

/-- At every vertex, the sum of the sizes of the overlapping diagonal groups is the same.
It counts with multiplicity, not as the cardinality of their union (Lamé, §II). -/
theorem incidence_at_vertex (m : ℕ) (v : Fin (m + 4)) :
    (∑ d : {d : ↥(choices (m + 4)) // d.val.1 = v.val ∨ d.val.2 = v.val},
      Fintype.card {T : Tri (m + 4) // d.val.val ∈ T.val}) =
        ∑ k : Fin (m + 1), P (k.val + 3) * P (m - k.val + 3) := by
  symm
  apply Fintype.sum_equiv (incidentEquiv m v)
  intro k
  exact (fixed_vertex_fibre m v k).symm

/-- Count the diagonal incidences by triangulation and by the actual labelled chord. -/
theorem diagonal_incidence (m : ℕ) :
    (m + 1) * P (m + 4) =
      ∑ k : Fin (m + 1), (m - k.val + 2) * (P (k.val + 3) * P (m - k.val + 3)) := by
  classical
  let fibre := fun d : ↥(choices (m + 4)) ↦ Fintype.card {T : Tri (m + 4) // d.val ∈ T.val}
  have eq := Fintype.card_congr (flagEquiv (m + 4))
  simp only [Fintype.card_sigma, Fintype.card_coe, card_active] at eq
  have enumerate : ∑ d, fibre d = ∑ p : Parameters m, fibre (ofParameter p) :=
    (Fintype.sum_equiv (Equiv.ofBijective _ (ofParameter_bijective m)) _ _ (fun _ ↦ rfl)).symm
  calc
    (m + 1) * P (m + 4) = ∑ d, fibre d := by
      simpa [P, Nat.mul_comm, Nat.add_sub_assoc] using eq
    _ = ∑ p : Parameters m, fibre (ofParameter p) := enumerate
    _ = ∑ k : Fin (m + 1), (m - k.val + 2) * (P (k.val + 3) * P (m - k.val + 3)) := by
      rw [Fintype.sum_sigma]
      simp [fibre, fixed_fibre]

/-- Display (2), without division: count each active diagonal at each of its two endpoints.
Here the polygon has `m+4` vertices, precisely the range where the original divisor is nonzero. -/
theorem vertex_recurrence (m : ℕ) :
    2 * (m + 1) * P (m + 4) =
      (m + 4) * ∑ k : Fin (m + 1), P (k.val + 3) * P (m - k.val + 3) := by
  let f := fun k : Fin (m + 1) ↦ P (k.val + 3) * P (m - k.val + 3)
  have h := diagonal_incidence m
  change _ = ∑ k : Fin (m + 1), (m - k.val + 2) * f k at h
  have rev :
      (∑ k : Fin (m + 1), (m - k.val + 2) * f k) =
        ∑ k : Fin (m + 1), (k.val + 2) * f k := by
    apply Fintype.sum_equiv Fin.revPerm
    intro k
    have hk := k.isLt
    have h₁ : k.rev.val = m - k.val := by rw [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, f, h₁, Nat.sub_sub_self (by omega : k.val ≤ m)]
    ac_rfl
  change _ = (m + 4) * ∑ k, f k
  calc
    2 * (m + 1) * P (m + 4) =
        (m + 1) * P (m + 4) + (m + 1) * P (m + 4) := by ring
    _ = (∑ k : Fin (m + 1), (m - k.val + 2) * f k) + ∑ k, (k.val + 2) * f k :=
      congrArg₂ (· + ·) h (h.trans rev)
    _ = (m + 4) * ∑ k, f k := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Nat.add_mul]
      congr 1
      have := k.isLt
      omega

private theorem edge_endpoints (m : ℕ) :
    P (m + 5) = 2 * P (m + 4) + ∑ k : Fin (m + 1), P (k.val + 3) * P (m - k.val + 3) := by
  have s := side_recurrence (m + 2)
  change P (m + 5) = ∑ j : Fin ((m + 1) + 1 + 1), P (j.val + 2) * P (m + 2 - j.val + 2) at s
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at s
  have zero : P 2 = 1 := by simp [P_eq_canonical, TauCeti.Polygon.card_triangulations_eq_catalan]
  simp only [Fin.val_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ, Nat.zero_add,
    Nat.sub_zero] at s
  rw [show m + 2 - (m + 1 + 1) = 0 by omega, Nat.zero_add, zero, one_mul, mul_one] at s
  have interior : (∑ j : Fin (m + 1), P (j.val + 1 + 2) * P (m + 2 - (j.val + 1) + 2)) =
      ∑ j : Fin (m + 1), P (j.val + 3) * P (m - j.val + 3) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show m + 2 - (j.val + 1) + 2 = m - j.val + 3 by have := j.isLt; omega]
  rw [interior] at s
  have normalized : P (m + 5) = P (m + 4) +
      ((∑ j : Fin (m + 1), P (j.val + 3) * P (m - j.val + 3)) + P (m + 4)) := s
  omega

/-- Display (3), free of division and covering the triangle as well: for every `n ≥ 3`,
`n Pₙ₊₁ = (4n − 6) Pₙ`. -/
theorem successive_triangulations (n : ℕ) (hn : 3 ≤ n) :
    n * P (n + 1) = (4 * n - 6) * P n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  cases j with
  | zero =>
    norm_num [P_eq_canonical, TauCeti.Polygon.card_triangulations_eq_catalan,
      catalan_two, catalan_one]
  | succ m =>
    have v := vertex_recurrence m
    have e := edge_endpoints m
    rw [show 3 + (m + 1) = m + 4 by omega]
    rw [show m + 4 + 1 = m + 5 by omega, e, Nat.mul_add, ← v]
    rw [show 4 * (m + 4) - 6 = 4 * m + 10 by omega]
    ring

end Papers.lame_polygon_triangulations
