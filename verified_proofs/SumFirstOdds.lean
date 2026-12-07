import Mathlib

open scoped BigOperators

theorem verified_sum_first_odds (n : ℕ) : (∑ i ∈ Finset.range n, (2*i+1 : ℕ)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
