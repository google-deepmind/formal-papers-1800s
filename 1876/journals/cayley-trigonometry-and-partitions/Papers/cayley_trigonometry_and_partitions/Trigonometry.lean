/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source: Arthur Cayley, "Theorems in Trigonometry and on Partitions" (1876),
first theorem, collected paper 634 (1896), p. 16. Public domain.
https://rcin.org.pl/dlibra/publication/168890/edition/142974
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Cayley's determinant of three products of sines -/

namespace Papers.cayley_trigonometry_and_partitions

@[expose] public section

open Real

private theorem productToSum (a b c : ℝ) :
    4 * (sin a * sin b * sin c) =
      sin (a + b - c) + sin (a - b + c) + sin (-a + b + c) - sin (a + b + c) := by
  simp only [sin_add, sin_sub, sin_neg, cos_add, cos_sub, cos_neg]
  ring

private theorem shiftedProduct (a b c x : ℝ) :
    4 * (sin (a + x) * sin (b + x) * sin (c + x)) =
      sin ((a + b - c) + x) + sin ((a - b + c) + x) +
        sin ((-a + b + c) + x) - sin ((a + b + c) + 3 * x) := by
  rw [productToSum]
  rw [show a + x + (b + x) - (c + x) = a + b - c + x by ring,
    show a + x - (b + x) + (c + x) = a - b + c + x by ring,
    show -(a + x) + (b + x) + (c + x) = -a + b + c + x by ring,
    show a + x + (b + x) + (c + x) = a + b + c + 3 * x by ring]

private theorem firstHarmonic (t f g h : ℝ) :
    sin (t + f) * sin (h - g) + sin (t + g) * sin (f - h) +
      sin (t + h) * sin (g - f) = 0 := by
  simp only [sin_add, sin_sub]
  ring

private theorem doubledDifference (f g h : ℝ) :
    2 * (sin (2 * f - g - h) * sin (h - g)) =
      cos (2 * (f - h)) - cos (2 * (f - g)) := by
  have e (a b : ℝ) : 2 * (sin a * sin b) = cos (a - b) - cos (a + b) := by
    rw [cos_sub, cos_add]
    ring
  rw [e]
  congr 1 <;> congr 1 <;> ring

private theorem thirdHarmonic (f g h : ℝ) :
    sin (2 * f - g - h) * sin (h - g) + sin (2 * g - h - f) * sin (f - h) +
      sin (2 * h - f - g) * sin (g - f) = 0 := by
  have symm (x y : ℝ) : cos (2 * (x - y)) = cos (2 * (y - x)) := by
    rw [show 2 * (x - y) = -(2 * (y - x)) by ring, cos_neg]
  have e₁ := doubledDifference f g h
  have e₂ := doubledDifference g h f
  have e₃ := doubledDifference h f g
  rw [symm f h] at e₁
  rw [symm f g] at e₁
  rw [symm g h] at e₂
  linarith only [e₁, e₂, e₃]

/-- Cayley's first theorem (Messenger of Mathematics 5, p. 164): the determinant
of the three shifted sine products, cosines, and sines is zero when the sum of
the six angles is zero. -/
theorem trigonometric_determinant (a b c f g h : ℝ)
    (hsum : a + b + c + f + g + h = 0) :
    Matrix.det !![sin (a + f) * sin (b + f) * sin (c + f), cos f, sin f;
                  sin (a + g) * sin (b + g) * sin (c + g), cos g, sin g;
                  sin (a + h) * sin (b + h) * sin (c + h), cos h, sin h] = 0 := by
  let p (x : ℝ) := sin (a + x) * sin (b + x) * sin (c + x)
  change Matrix.det !![p f, cos f, sin f; p g, cos g, sin g; p h, cos h, sin h] = 0
  have hf := shiftedProduct a b c f
  have hg := shiftedProduct a b c g
  have hh := shiftedProduct a b c h
  rw [show a + b + c + 3 * f = 2 * f - g - h by linarith only [hsum]] at hf
  rw [show a + b + c + 3 * g = 2 * g - h - f by linarith only [hsum]] at hg
  rw [show a + b + c + 3 * h = 2 * h - f - g by linarith only [hsum]] at hh
  have cyclic : p f * sin (h - g) + p g * sin (f - h) + p h * sin (g - f) = 0 := by
    dsimp only [p]
    linear_combination (sin (h-g) * hf + sin (f-h) * hg + sin (g-f) * hh +
      firstHarmonic (a+b-c) f g h + firstHarmonic (a-b+c) f g h +
      firstHarmonic (-a+b+c) f g h - thirdHarmonic f g h) / 4
  rw [Matrix.det_fin_three]
  change p f * cos g * sin h - p f * sin g * cos h - cos f * p g * sin h +
    cos f * sin g * p h + sin f * p g * cos h - sin f * cos g * p h = 0
  simp only [sin_sub] at cyclic
  linear_combination cyclic

end
end Papers.cayley_trigonometry_and_partitions
