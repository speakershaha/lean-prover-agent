import Mathlib

theorem verified_difference_squares (x y : ℤ) : (x + y) * (x - y) = x^2 - y^2 := by
  ring
