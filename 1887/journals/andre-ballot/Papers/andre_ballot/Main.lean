/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: D. André, Solution directe du problème résolu par M. Bertrand,
Comptes rendus de l'Académie des sciences 105 (1887), 436–437. Public-domain original.
-/
module

public import Mathlib.Data.Nat.Find
public import PaperLib.Combinatorics.Enumerative.Ballot
public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Enumerative.UpperLatticePath

/-!
# André's direct solution of the ballot problem

A is true and B is false. An unfavorable order either starts with B or ties
for the first time at the end of a block uB. Delete this B and move u to the
end. The inverse cuts off the *shortest strictly positive suffix*, not the
suffix after a global minimum. The first vote labels the two copies of the
same smaller sample space. Neither direction reflects any steps.
-/

namespace Papers.andre_ballot

open Combinatorics PaperLib.CylindricPartition

public section

/-- Length of the longest prefix that has always led strictly, possibly zero. -/
@[expose] def lastLead (w : List Bool) : ℕ :=
  Nat.findGreatest (fun i ↦ IsBallotSequence ((w.take i).count true)
    ((w.take i).count false) (w.take i)) w.length

/-- Position before the shortest suffix with more A's than B's, if one exists. -/
@[expose] def suffixStart (w : List Bool) : ℕ :=
  Nat.findGreatest (fun j ↦ (w.drop j).count false < (w.drop j).count true) w.length

/-- On unfavorable orders, label by the first vote and delete the first vote
at which A does not lead, transposing the surrounding blocks. -/
@[expose] def transposeAtLoss (w : List Bool) : Bool × List Bool :=
  let i := lastLead w
  (decide (0 < i), w.drop (i + 1) ++ w.take i)

/-- For an initial B, prepend B. Otherwise move the shortest positive suffix
to the front and insert B immediately after it. -/
@[expose] def restore (t : Bool) (y : List Bool) : List Bool :=
  if t then y.drop (suffixStart y) ++ false :: y.take (suffixStart y) else false :: y

/-- The two cases of the correspondence on pp. 436–437, with first-vote tag. -/
inductive Exchange : List Bool → Bool → List Bool → Prop
  /-- The first vote is already unfavorable. -/
  | first (v : List Bool) : Exchange (false :: v) false v
  /-- The strictly leading prefix u has excess one, so uB ends in the first tie. -/
  | tie {u : List Bool} (hu : IsBallotSequence (u.count false + 1) (u.count false) u)
      (v : List Bool) : Exchange (u ++ false :: v) true (v ++ u)

variable {w y u : List Bool} {t : Bool}

/-- The tag is the actual first letter; it is not an arbitrary enumeration index. -/
theorem Exchange.first_vote (h : Exchange w t y) : w.head? = some t := by
  cases h with
  | first => rfl
  | @tie u hu v =>
    have hn : u ≠ [] := by
      intro he
      have hc := hu.1
      simp [he] at hc
    rw [List.head?_append, List.head?_eq_some_head hn, hu.head_eq_true hn]
    rfl

/-- Exactly one B is lost, with no change to the number of A's. -/
theorem Exchange.counts (h : Exchange w t y) :
    w.count true = y.count true ∧ w.count false = y.count false + 1 := by
  cases h <;> simp [Nat.add_comm, Nat.add_assoc]

/-! ### The first failure of strict leadership -/

/-- A failing vote exists and is a B. All votes before it form either the
empty block or a strictly leading block of excess one. -/
theorem first_loss (hw : ¬IsBallotSequence (w.count true) (w.count false) w) :
    Exchange w (transposeAtLoss w).1 (transposeAtLoss w).2 := by
  let i := lastLead w
  let u := w.take i
  let v := w.drop (i + 1)
  have hu : IsBallotSequence (u.count true) (u.count false) u := by
    apply Nat.findGreatest_spec (m := 0) (P := fun k ↦ IsBallotSequence
      ((w.take k).count true) ((w.take k).count false) (w.take k)) (Nat.zero_le w.length)
    simp
    omega
  have hi : i < w.length := by
    by_contra! h
    have he : u = w := List.take_of_length_le h
    rw [he] at hu
    exact hw hu
  have hfail : (w.take (i + 1)).count true ≤ (w.take (i + 1)).count false := by
    by_contra! hp
    have hle : i + 1 ≤ i := by
      apply Nat.le_findGreatest (P := fun k ↦ IsBallotSequence
        ((w.take k).count true) ((w.take k).count false) (w.take k)) (Nat.succ_le_of_lt hi)
      refine ⟨rfl, rfl, fun k hk hk' ↦ ?_⟩
      rw [List.length_take_of_le hi] at hk'
      rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
      · rw [List.take_take, Nat.min_self]
        exact hp
      have hk'' : k ≤ i := by omega
      rw [List.take_take, Nat.min_eq_left hk']
      have hpos := hu.2.2 k hk (by rw [List.length_take_of_le hi.le]; exact hk'')
      rwa [List.take_take, Nat.min_eq_left hk''] at hpos
    omega
  rw [← List.take_concat_get' w i hi, List.count_append, List.count_append] at hfail
  have he : i = 0 ∨ u.count false < u.count true := by
    by_cases hz : i = 0
    · exact Or.inl hz
    · have hp := hu.2.2 u.length (by rw [List.length_take_of_le hi.le]; omega) le_rfl
      rw [List.take_length] at hp
      exact Or.inr hp
  have hweak : u.count false ≤ u.count true := by
    rcases he with hz | h
    · simp [u, hz]
    · exact h.le
  change u.count true + [w[i]].count true ≤ u.count false + [w[i]].count false at hfail
  have hb : w[i] = false := by
    cases hc : w[i] with
    | false => rfl
    | true =>
      rw [hc] at hfail
      simp only [List.count_singleton_self, List.count_cons_of_ne
        (by decide : true ≠ false), List.count_nil, Nat.add_zero] at hfail
      omega
  have hw' : w = u ++ false :: v := by
    rw [← hb, List.cons_getElem_drop_succ, List.take_append_drop]
  change Exchange w (decide (0 < i)) (v ++ u)
  rw [hw']
  rcases he with hz | hp
  · have hu' : u = [] := by simp [u, hz]
    rw [hu', List.append_nil, List.nil_append, hz]
    exact .first v
  · have hip : 0 < i := by
      by_contra! h
      simp [u, Nat.eq_zero_of_le_zero h] at hp
    rw [decide_eq_true hip]
    simp only [hb, List.count_singleton_self, List.count_cons_of_ne
      (by decide : false ≠ true), List.count_nil, Nat.add_zero] at hfail
    exact .tie ⟨by omega, rfl, hu.2.2⟩ v

private theorem cut_at_B (v : List Bool)
    (h : u = [] ∨ IsBallotSequence (u.count false + 1) (u.count false) u) :
    lastLead (u ++ false :: v) = u.length ∧
      ∀ a b, ¬IsBallotSequence a b (u ++ false :: v) := by
  let x := u ++ false :: v
  have hlen : u.length + 1 ≤ x.length := by simp [x]
  have hstop : (x.take (u.length + 1)).count true ≤ (x.take (u.length + 1)).count false := by
    have ht : x.take (u.length + 1) = u ++ [false] := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rfl
    rw [ht, List.count_append, List.count_append]
    rcases h with rfl | hu
    · decide
    · simp [hu.1]
  constructor
  · apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by simp, fun hn ↦ ?_, ?_⟩
    · rw [List.take_left]
      rcases h with rfl | hu
      · exact absurd rfl hn
      · exact ⟨rfl, rfl, hu.2.2⟩
    · intro n hn hn' hg
      have hp := hg.2.2 (u.length + 1) (by omega) (by rw [List.length_take]; omega)
      rw [List.take_take, Nat.min_eq_left hn] at hp
      exact (not_lt_of_ge hstop) hp
  · intro a b hg
    exact (not_lt_of_ge hstop) (hg.2.2 _ (by omega) hlen)

/-- Each of the two indicated cuts is the one found by the forward scan. -/
theorem Exchange.forward (h : Exchange w t y) : transposeAtLoss w = (t, y) := by
  cases h with
  | first =>
    have hc : lastLead (false :: y) = 0 := (cut_at_B (u := []) y (.inl rfl)).1
    simp [transposeAtLoss, hc]
  | @tie u hu v =>
    have hp : 0 < u.length := by rw [length_of_isBallotSequence hu]; omega
    have hc := (cut_at_B v (.inr hu)).1
    have hd : (u ++ false :: v).drop (u.length + 1) = v := by
      rw [← List.drop_drop, List.drop_left]
      rfl
    simp only [transposeAtLoss, hc, decide_eq_true hp, List.take_left, hd]

/-- Neither branch accidentally constructs a favorable order. -/
theorem Exchange.unfavorable (h : Exchange w t y) (a b : ℕ) :
    ¬IsBallotSequence a b w := by
  cases h with
  | first => exact (cut_at_B (u := []) y (.inl rfl)).2 a b
  | tie hu v => exact (cut_at_B v (.inr hu)).2 a b

/-! ### The inverse cut -/

private theorem split_count (u : List Bool) (k : ℕ) (b : Bool) :
    (u.take k).count b + (u.drop k).count b = u.count b := by
  rw [← List.count_append, List.take_append_drop]

private theorem unit_of_shortest (hp : u.count false < u.count true)
    (hs : ∀ k, 1 ≤ k → k ≤ u.length → (u.drop k).count true ≤ (u.drop k).count false) :
    IsBallotSequence (u.count false + 1) (u.count false) u := by
  have hunit : u.count true = u.count false + 1 := by
    cases u with
    | nil => simp at hp
    | cons b l =>
      have htail : l.count true ≤ l.count false := hs 1 le_rfl (by simp)
      cases b <;> simp only [List.count_cons_self, List.count_cons_of_ne
        (by decide : false ≠ true), List.count_cons_of_ne (by decide : true ≠ false)] at hp ⊢ <;>
        omega
  refine ⟨hunit, rfl, fun k hk hk' ↦ ?_⟩
  have := hs k hk hk'
  have := split_count u k true
  have := split_count u k false
  omega

/-- At the reverse cut the suffix has excess one, every nonempty prefix of
it leads, and every proper suffix of it is nonpositive. -/
theorem shortest_positive_suffix (hy : y.count false < y.count true) :
    let z := y.drop (suffixStart y)
    IsBallotSequence (z.count false + 1) (z.count false) z ∧
      ∀ k, 1 ≤ k → k ≤ z.length → (z.drop k).count true ≤ (z.drop k).count false := by
  let j := suffixStart y
  have hj : j ≤ y.length := Nat.findGreatest_le
    (P := fun n ↦ (y.drop n).count false < (y.drop n).count true) y.length
  have hp : (y.drop j).count false < (y.drop j).count true := by
    apply Nat.findGreatest_spec (m := 0)
      (P := fun n ↦ (y.drop n).count false < (y.drop n).count true) (Nat.zero_le y.length)
    simpa using hy
  have hs : ∀ k, 1 ≤ k → k ≤ (y.drop j).length →
      ((y.drop j).drop k).count true ≤ ((y.drop j).drop k).count false := by
    intro k hk hk'
    rw [List.length_drop] at hk'
    rw [List.drop_drop]
    by_contra! h
    have : j + k ≤ j := Nat.le_findGreatest
      (P := fun n ↦ (y.drop n).count false < (y.drop n).count true) (by omega : j + k ≤ y.length) h
    omega
  exact ⟨unit_of_shortest hp hs, hs⟩

/-- Conversely, a leading block of excess one at the end of any word
is exactly its shortest positive suffix. -/
theorem suffixStart_append (v : List Bool)
    (hu : IsBallotSequence (u.count false + 1) (u.count false) u) :
    suffixStart (v ++ u) = v.length := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by simp, fun _ ↦ ?_, ?_⟩
  · rw [List.drop_left, hu.1]
    exact Nat.lt_succ_self _
  · intro n hn hn'
    rw [List.length_append] at hn'
    rw [List.drop_append, List.drop_eq_nil_of_le hn.le, List.nil_append]
    have := hu.2.2 (n - v.length) (by omega) (by omega)
    have := split_count u (n - v.length) true
    have := split_count u (n - v.length) false
    have := hu.1
    omega

/-- With a positive total on the smaller word, both choices of label work. -/
theorem restored (t : Bool) (hy : y.count false < y.count true) :
    Exchange (restore t y) t y := by
  cases t with
  | false => exact .first y
  | true =>
    have h := Exchange.tie (shortest_positive_suffix hy).1 (y.take (suffixStart y))
    rw [List.take_append_drop] at h
    exact h

/-- The prescribed inverse recovers the original order, including the initial vote. -/
theorem Exchange.backward (h : Exchange w t y) : restore t y = w := by
  cases h with
  | first => rfl
  | @tie u hu v =>
    change (v ++ u).drop (suffixStart (v ++ u)) ++
      false :: (v ++ u).take (suffixStart (v ++ u)) = _
    rw [suffixStart_append v hu, List.drop_left, List.take_left]

/-! ### Finite sample spaces and counts -/

/-- All orders with a votes for A and b votes for B; the horizontal axis counts B. -/
abbrev Orders (a b : ℕ) := LatticePath (0, 0) ((b : ℤ), (a : ℤ))

/-- André's unfavorable orders, relative to the given vote totals. -/
abbrev Adverse (a b : ℕ) := {x : Orders a b // ¬IsBallotSequence a b x.steps}

variable {a b q : ℕ}

private def pack (x : List Bool) (hA : x.count true = a) (hB : x.count false = b) :
    Orders a b :=
  ⟨x, by simp [endPoint_def, hA, hB]⟩

private theorem adverse_exchange (x : Adverse a b) :
    Exchange x.val.steps (transposeAtLoss x.val.steps).1 (transposeAtLoss x.val.steps).2 := by
  apply first_loss
  have hA : x.val.steps.count true = a := by have := x.val.count_true; omega
  have hB : x.val.steps.count false = b := by have := x.val.count_false; omega
  rw [hA, hB]
  exact x.property

private theorem inverse_exchange (ha : q < a) (t : Bool) (z : Orders a q) :
    Exchange (restore t z.steps) t z.steps := by
  apply restored
  have := z.count_true
  have := z.count_false
  omega

/-- The two classes of unfavorable orders are each in bijection with all
orders having one fewer B. The map works also in the tied case a = q + 1. -/
def transposition (ha : q < a) : Adverse a (q + 1) ≃ Bool × Orders a q where
  toFun x :=
    let h := (adverse_exchange x).counts
    ((transposeAtLoss x.val.steps).1,
      pack (transposeAtLoss x.val.steps).2 (by have := x.val.count_true; omega)
        (by have := x.val.count_false; omega))
  invFun z :=
    let h := inverse_exchange ha z.1 z.2
    ⟨pack (restore z.1 z.2.steps)
        (by have := h.counts; have := z.2.count_true; omega)
        (by have := h.counts; have := z.2.count_false; omega), h.unfavorable _ _⟩
  left_inv x := Subtype.ext (LatticePath.ext (adverse_exchange x).backward)
  right_inv z := by
    have h := (inverse_exchange ha z.1 z.2).forward
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    exact Prod.ext hf (LatticePath.ext hs)

/-- Both the first-vote label and the actual transformation of the underlying word. -/
theorem transposition_spec (ha : q < a) (x : Adverse a (q + 1)) :
    x.val.steps.head? = some (transposition ha x).1 ∧
      Exchange x.val.steps (transposition ha x).1 (transposition ha x).2.steps :=
  ⟨(adverse_exchange x).first_vote, adverse_exchange x⟩

/-- The inverse computes the indicated backward cut on the underlying order. -/
theorem transposition_symm_apply (ha : q < a) (t : Bool) (z : Orders a q) :
    ((transposition ha).symm (t, z)).val.steps = restore t z.steps := by
  have he := (transposition_spec ha ((transposition ha).symm (t, z))).2
  rw [Equiv.apply_symm_apply] at he
  exact he.backward.symm

private def favorableEquiv (a b : ℕ) :
    {x : Orders a b // IsBallotSequence a b x.steps} ≃ ↥(ballotSequences a b) where
  toFun x := ⟨x.val.steps, mem_ballotSequences_iff.mpr x.property⟩
  invFun y :=
    let h := mem_ballotSequences_iff.mp y.property
    ⟨pack y.val h.1 h.2.1, h⟩
  left_inv _ := Subtype.ext (LatticePath.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem total_orders (a b : ℕ) : Fintype.card (Orders a b) = (a + b).choose b := by
  simpa only [zero_add] using LatticePath.card_add_natCast (0, 0) b a

/-- Q: the factor two comes from the two disjoint first-vote classes. -/
theorem unfavorable_count (ha : q < a) :
    Fintype.card (Adverse a (q + 1)) = 2 * (a + q).choose q := by
  rw [Fintype.card_congr (transposition ha), Fintype.card_prod, Fintype.card_bool, total_orders]

/-- P and Q account for all orders. -/
theorem combined_count (a b : ℕ) :
    (ballotSequences a b).card + Fintype.card (Adverse a b) = (a + b).choose b := by
  let p := fun x : Orders a b ↦ IsBallotSequence a b x.steps
  have h := Fintype.card_congr (favorableEquiv a b)
  rw [Fintype.card_coe] at h
  rw [← h, ← total_orders, Fintype.card_subtype_compl p]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le p)

/-- André's formula for Q, multiplied through by a! (b−1)!, with b = q + 1. -/
theorem unfavorable_factorial (ha : q < a) :
    Fintype.card (Adverse a (q + 1)) * a.factorial * q.factorial =
      2 * (a + q).factorial := by
  rw [unfavorable_count ha, mul_assoc 2, mul_assoc 2,
    Nat.add_choose_mul_factorial_mul_factorial]

/-- André's formula for P, multiplied through by a! b!, from the same partition. -/
theorem favorable_factorial (ha : b < a) :
    (ballotSequences a b).card * a.factorial * b.factorial =
      (a - b) * (a + b - 1).factorial := by
  cases b with
  | zero =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [card_ballotSequences_zero_right, Nat.factorial_zero, one_mul, mul_one,
      Nat.add_zero, Nat.sub_zero, Nat.succ_sub_one, Nat.factorial_succ]
  | succ q =>
    have h := combined_count a (q + 1)
    have hq := unfavorable_factorial (a := a) (q := q) (by omega)
    have htot := Nat.add_choose_mul_factorial_mul_factorial a (q + 1)
    rw [← h, add_mul, add_mul, Nat.factorial_succ q,
      show a + (q + 1) = a + q + 1 by omega, Nat.factorial_succ (a + q)] at htot
    rw [show a + (q + 1) - 1 = a + q by omega]
    apply Nat.add_right_cancel (m := (q + 1) * (2 * (a + q).factorial))
    rw [Nat.factorial_succ q]
    calc
      _ = (a + q + 1) * (a + q).factorial := by
        rw [← htot, ← hq]
        ring
      _ = _ := by
        rw [← mul_assoc (q + 1), ← add_mul, show a - (q + 1) + (q + 1) * 2 =
          a + q + 1 by omega]

/-- The probability under the uniform distribution on the original sample space.
The strict majority hypothesis also excludes an empty sample of votes. -/
theorem ballot_probability (ha : b < a) :
    ((ballotSequences a b).card : ℚ) / (Fintype.card (Orders a b) : ℚ) =
      ((a : ℚ) - (b : ℚ)) / ((a : ℚ) + (b : ℚ)) := by
  rw [total_orders, card_ballotSequences_rat ha, mul_div_cancel_right₀]
  exact_mod_cast (Nat.choose_pos (show b ≤ a + b by omega)).ne'

/-! ### Concrete votes -/

/-- The printed example on p. 437: AABBABAA loses the fourth vote, with label A. -/
theorem printed_example :
    transposeAtLoss [true, true, false, false, true, false, true, true] =
      (true, [true, false, true, true, true, true, false]) ∧
    restore true [true, false, true, true, true, true, false] =
      [true, true, false, false, true, false, true, true] := by
  decide

example : transposeAtLoss [false, true, true] = (false, [true, true]) := by decide

example : IsBallotSequence 3 2 [true, true, true, false, false] := by decide

end

end Papers.andre_ballot
