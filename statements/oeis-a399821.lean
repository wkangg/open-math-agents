import Mathlib

/-!
# OEIS A399821

Source: https://oeis.org/A399821
Credit: @wkangg

For each `n` starting at zero, bound the size of a prime cluster with gaps
at most `2 * n` by the greatest size of an admissible tuple with the same
gap restriction. The conjecture is that clusters attaining this bound occur
arbitrarily far out.
-/

namespace OMA.S_oeis_a399821

/-- Bound each gap between adjacent members of a finite set. -/
def HasSmallGaps (n : ℕ) (xs : Finset ℕ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x < y → (∀ z ∈ xs, ¬ (x < z ∧ z < y)) → y - x ≤ 2 * n

/-- An admissible tuple omits at least one residue class modulo each prime. -/
def Admissible (xs : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a < p, ∀ x ∈ xs, x % p ≠ a

/-- A nonempty block of consecutive primes with the prescribed gap bound. -/
def IsPrimeCluster (n : ℕ) (xs : Finset ℕ) : Prop :=
  xs.Nonempty ∧ HasSmallGaps n xs ∧ (∀ x ∈ xs, x.Prime) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, ∀ p : ℕ, x < p → p < y → p.Prime → p ∈ xs

theorem main : ∀ n : ℕ, ∃ k : ℕ,
    IsGreatest {size | ∃ xs : Finset ℕ, xs.Nonempty ∧ Admissible xs ∧
      HasSmallGaps n xs ∧ xs.card = size} k ∧
    ∀ B : ℕ, ∃ xs : Finset ℕ,
      IsPrimeCluster n xs ∧ xs.card = k ∧ ∀ x ∈ xs, B < x := by
  sorry

end OMA.S_oeis_a399821
