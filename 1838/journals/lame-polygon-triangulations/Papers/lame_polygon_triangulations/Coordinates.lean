/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: G. Lamé, letter to J. Liouville on triangulating a convex polygon (1838), pp. 505–507.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin

/-!
# Cutting a cyclically labelled polygon along a fixed chord

A chord has two vertex indices in increasing order. Cutting the marked chord removes the
interior vertices of one arc to obtain the outer polygon (a monotone relabelling), and
translates the other arc to start at zero. The formulae below retain the *actual* endpoints.
-/

@[expose] public section

namespace Papers.lame_polygon_triangulations

/-- Two vertex indices, in the linear order starting at vertex zero. -/
abbrev Pair := ℕ × ℕ

/-- Non-edge chords of the cyclically labelled polygon. The closing edge is not a diagonal. -/
def Good (n : ℕ) (d : Pair) : Prop :=
  d.1 + 2 ≤ d.2 ∧ d.2 < n ∧ ¬(d.1 = 0 ∧ d.2 + 1 = n)

instance (n : ℕ) (d : Pair) : Decidable (Good n d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ¬(_ ∧ _)))

/-- Strict endpoint alternation is crossing for chords of a convex polygon. -/
def Cross (d e : Pair) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

theorem cross_comm (d e : Pair) : Cross d e ↔ Cross e d := or_comm

/-- The finite set of genuine, unordered diagonals (stored once each). -/
def choices (n : ℕ) : Finset Pair :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (Good n)

@[simp] theorem mem_choices {n : ℕ} {d : Pair} : d ∈ choices n ↔ Good n d := by
  simp only [choices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h
  exact ⟨by have := h.1; have := h.2.1; omega, h.2.1⟩

/-- A marked diagonal with `a` inner vertices in the open arc, starting at vertex `i`. -/
def chord (i a : ℕ) : Pair := (i, i + a + 1)

/-- Translation embedding the inner subpolygon. -/
def inside (i : ℕ) (u : Pair) : Pair := (i + u.1, i + u.2)

/-- Increasing vertex embedding that skips the open arc of length `a`. -/
def skip (i a x : ℕ) : ℕ := if x ≤ i then x else x + a

/-- Embed both endpoints of an outer subpolygon chord. -/
def outside (i a : ℕ) (u : Pair) : Pair := (skip i a u.1, skip i a u.2)

theorem good_chord {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : i ≤ b) :
    Good (a + b + 2) (chord i a) := by
  simp only [Good, chord]; omega

theorem skip_strictMono (i a : ℕ) : StrictMono (skip i a) := by
  intro x y h
  simp only [skip]; split_ifs <;> omega

theorem inside_injective (i : ℕ) : Function.Injective (inside i) := by
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  simpa [inside] using h

theorem outside_injective (i a : ℕ) : Function.Injective (outside i a) := by
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  exact Prod.ext ((skip_strictMono i a).injective (congrArg Prod.fst h))
    ((skip_strictMono i a).injective (congrArg Prod.snd h))

@[simp] theorem cross_inside {i : ℕ} {u v : Pair} :
    Cross (inside i u) (inside i v) ↔ Cross u v := by
  simp [Cross, inside]

@[simp] theorem cross_outside {i a : ℕ} {u v : Pair} :
    Cross (outside i a u) (outside i a v) ↔ Cross u v := by
  simp only [Cross, outside, (skip_strictMono i a).lt_iff_lt]

theorem good_inside {a b i : ℕ} (hi : i ≤ b) {u : Pair} (h : Good (a + 2) u) :
    Good (a + b + 2) (inside i u) ∧ inside i u ≠ chord i a ∧ ¬Cross (inside i u) (chord i a) := by
  simp only [Good, inside, chord, ne_eq, Prod.mk.injEq, Cross] at *
  omega

theorem good_outside {a b i : ℕ} (hi : i ≤ b) {u : Pair} (h : Good (b + 2) u) :
    Good (a + b + 2) (outside i a u) ∧ outside i a u ≠ chord i a ∧
      ¬Cross (outside i a u) (chord i a) := by
  simp only [Good, outside, skip, chord, ne_eq, Prod.mk.injEq, Cross] at *
  split_ifs <;> omega

theorem parts_separate {a b i : ℕ} {u v : Pair}
    (hu : Good (a + 2) u) (hv : Good (b + 2) v) :
    inside i u ≠ outside i a v ∧ ¬Cross (inside i u) (outside i a v) := by
  simp only [Good, inside, outside, skip, ne_eq, Prod.mk.injEq, Cross] at *
  split_ifs <;> omega

/-- Every compatible chord other than the cut itself belongs to exactly one complementary
subpolygon (uniqueness follows from `parts_separate` and injectivity of the two embeddings). -/
theorem classify_chord {a b i : ℕ} (hi : i ≤ b) {v : Pair} (hv : Good (a + b + 2) v)
    (hne : v ≠ chord i a) (hc : ¬Cross v (chord i a)) :
    (∃ u, Good (a + 2) u ∧ inside i u = v) ∨
      (∃ u, Good (b + 2) u ∧ outside i a u = v) := by
  rcases v with ⟨x, y⟩
  simp only [Good, chord, Cross, ne_eq, Prod.mk.injEq] at hv hne hc
  by_cases h : i ≤ x ∧ y ≤ i + a + 1
  · left
    refine ⟨(x - i, y - i), ?_, ?_⟩
    · simp only [Good]; omega
    · simp only [inside, Prod.mk.injEq]; omega
  · right
    refine ⟨(if x ≤ i then x else x - a, if y ≤ i then y else y - a), ?_, ?_⟩
    · simp only [Good]; split_ifs <;> omega
    · simp only [outside, skip, Prod.mk.injEq]; split_ifs <;> omega

/-- A pairwise noncrossing family containing every chord compatible with the family.
The main module identifies this coordinate form with the released finite polygon model. -/
def Complete (n : ℕ) (s : Finset Pair) : Prop :=
  ∀ d, d ∈ s ↔ Good n d ∧ ∀ e ∈ s, ¬Cross d e

/-- A triangulation with an explicit set of active labelled diagonals. -/
abbrev Tri (n : ℕ) := {s : Finset Pair // Complete n s}

/-- Diagonals on a subpolygon whose images occur in `s`. -/
def restrictTo (n : ℕ) (f : Pair → Pair) (s : Finset Pair) : Finset Pair :=
  (choices n).filter fun d ↦ f d ∈ s

@[simp] theorem mem_restrictTo {n : ℕ} {f : Pair → Pair} {s : Finset Pair} {d : Pair} :
    d ∈ restrictTo n f s ↔ Good n d ∧ f d ∈ s := by simp [restrictTo]

/-- Glue two triangulations along the actual common diagonal. -/
def joinAt (i a : ℕ) (s t : Finset Pair) : Finset Pair :=
  insert (chord i a) (s.image (inside i) ∪ t.image (outside i a))

@[simp] theorem mem_joinAt {i a : ℕ} {s t : Finset Pair} {d : Pair} :
    d ∈ joinAt i a s t ↔ d = chord i a ∨ (∃ u ∈ s, inside i u = d) ∨
      ∃ v ∈ t, outside i a v = d := by simp [joinAt]

end Papers.lame_polygon_triangulations
