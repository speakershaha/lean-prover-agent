/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-! # Infinitely many record prime gaps -/

@[expose] public section

namespace MaximalPrimeGap

/-- Index of a strict record among the gaps between consecutive primes. -/
def IsMaximalPrimeGapIndex (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → primeGap m < primeGap n

/-- Infinitely many indices achieve a strictly larger gap than all previous ones. -/
@[category textbook, AMS 11]
theorem infinite_maximalPrimeGapIndex :
    {n : ℕ | IsMaximalPrimeGapIndex n}.Infinite := by
  classical
  -- The integers F + 2, ..., F + (B + 2) all have a proper divisor.
  have unbounded (B : ℕ) : ∃ i, B < primeGap i := by
    let F := (B + 2).factorial
    let c := Nat.count Nat.Prime (F + 2)
    have hF : 0 < F := Nat.factorial_pos _
    have hc : 0 < c := by
      by_contra! h
      have hzero : (F + 2).primeCounting' = 0 := Nat.eq_zero_of_le_zero h
      have := Nat.primeCounting'_eq_zero_iff.mp hzero
      omega
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    have hprev : Nat.nth Nat.Prime i < F + 2 :=
      Nat.nth_lt_of_lt_count (show i < c by omega)
    let p := Nat.nth Nat.Prime (i + 1)
    have hp : p.Prime := Nat.prime_nth_prime _
    have hlo : F + 2 ≤ p := by
      change F + 2 ≤ Nat.nth Nat.Prime i.succ
      rw [← hi]
      exact Nat.le_nth_count Nat.infinite_setOfPred_prime _
    have hhi : F + (B + 2) < p := by
      by_contra! h
      let d := p - F
      have hd : 2 ≤ d := by dsimp [d]; omega
      have hdb : d ≤ B + 2 := by dsimp [d]; omega
      have hsum : F + d = p := by dsimp [d]; omega
      have hdiv : d ∣ p := hsum ▸ dvd_add (Nat.dvd_factorial (by omega) hdb) dvd_rfl
      rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega
    refine ⟨i, ?_⟩
    change B < p - Nat.nth Nat.Prime i
    omega
  -- Choose the first gap exceeding every gap through index N.
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B := (Finset.range (N + 1)).sup primeGap
  let j := Nat.find (unbounded B)
  have hj : B < primeGap j := Nat.find_spec (unbounded B)
  refine ⟨j, ?_, ?_⟩
  · intro m hm
    exact lt_of_le_of_lt (le_of_not_gt (Nat.find_min (unbounded B) hm)) hj
  · by_contra! h
    have : primeGap j ≤ B := Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega))
    omega
