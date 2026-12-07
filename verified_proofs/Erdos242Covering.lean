import Mathlib

/-- The existential conclusion of the upstream Erdos242.erdos_242 declaration. -/
abbrev Erdos242.OrderedTriple (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem Erdos242.even (k : ℕ) : Erdos242.OrderedTriple (2 * k + 4) := by
  refine ⟨k + 2, k + 3, (k + 2) * (k + 3), ?_, ?_, ?_, ?_⟩
  · omega
  · ring_nf; omega
  · ring_nf; omega
  · push_cast
    field_simp
    ring

theorem Erdos242.multiple_three (k : ℕ) : Erdos242.OrderedTriple (3 * k + 3) := by
  refine ⟨k + 1, 4 * (k + 1), 12 * (k + 1), ?_, ?_, ?_, ?_⟩
  · omega
  · ring_nf; omega
  · ring_nf; omega
  · push_cast
    field_simp
    ring

theorem Erdos242.two_mod_three (k : ℕ) : Erdos242.OrderedTriple (3 * k + 5) := by
  refine ⟨k + 2, 3 * k + 5, (k + 2) * (3 * k + 5), ?_, ?_, ?_, ?_⟩
  · omega
  · ring_nf; omega
  · ring_nf; omega
  · push_cast
    field_simp
    ring

theorem Erdos242.three_mod_four (k : ℕ) : Erdos242.OrderedTriple (4 * k + 3) := by
  refine ⟨k + 1, (k + 1) * (4 * k + 3) + 1, ((k + 1) * (4 * k + 3)) * ((k + 1) * (4 * k + 3) + 1), ?_, ?_, ?_, ?_⟩
  · omega
  · ring_nf; omega
  · ring_nf; omega
  · push_cast
    field_simp
    ring

theorem Erdos242.five_mod_eight (k : ℕ) : Erdos242.OrderedTriple (8 * k + 5) := by
  refine ⟨2 * k + 2, (k + 1) * (8 * k + 5), 2 * ((k + 1) * (8 * k + 5)), ?_, ?_, ?_, ?_⟩
  · omega
  · ring_nf; omega
  · ring_nf; omega
  · push_cast
    field_simp
    ring

/-- All residue classes modulo 24 except 1 admit three distinct unit fractions. -/
theorem Erdos242.cover_mod24 (n : ℕ) (hn : 2 < n) (hr : n % 24 ≠ 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases he : n % 2 = 0
  · rw [show n = 2 * (n / 2 - 2) + 4 by omega]
    exact Erdos242.even _
  by_cases ht : n % 3 = 0
  · rw [show n = 3 * (n / 3 - 1) + 3 by omega]
    exact Erdos242.multiple_three _
  by_cases ht' : n % 3 = 2
  · rw [show n = 3 * (n / 3 - 1) + 5 by omega]
    exact Erdos242.two_mod_three _
  by_cases hf : n % 4 = 3
  · rw [show n = 4 * (n / 4) + 3 by omega]
    exact Erdos242.three_mod_four _
  have h : n % 8 = 5 := by omega
  rw [show n = 8 * (n / 8) + 5 by omega]
  exact Erdos242.five_mod_eight _
