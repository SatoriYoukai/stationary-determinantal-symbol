import Mathlib

/-!
Eventual constancy on the two integer tails.

-/

namespace Dpp

/-- If every supported displacement preserves membership outside a bounded region,
connectivity makes membership constant on each tail, possibly with different values. -/
theorem cutTails {a : ℤ → ℂ} {s : Set ℤ}
    (hc : ∀ t : Set ℤ, t.Nonempty → tᶜ.Nonempty → ∃ i ∈ t, ∃ j ∉ t, a (j - i) ≠ 0)
    (hp : ∀ d : ℤ, a d ≠ 0 → ∃ N : ℤ, ∀ i : ℤ, (N ≤ i ∨ i ≤ -N) →
      (i ∈ s ↔ i + d ∈ s)) :
    (BddAbove s ∨ BddAbove sᶜ) ∧ (BddBelow s ∨ BddBelow sᶜ) := by
  let t : Set ℤ := {d | ∃ N : ℤ, ∀ i : ℤ, (N ≤ i ∨ i ≤ -N) → (i ∈ s ↔ i + d ∈ s)}
  have hzero : (0 : ℤ) ∈ t := by
    exact ⟨0, fun i _ => by simp⟩
  have hone : (1 : ℤ) ∈ t := by
    by_contra h
    obtain ⟨i, hi, j, hj, hij⟩ := hc t ⟨0, hzero⟩ ⟨1, h⟩
    obtain ⟨M, hM⟩ := hi
    obtain ⟨K, hK⟩ := hp (j - i) hij
    apply hj
    -- The first shift by i must leave the starting point far enough out
    -- for the second shift by j - i to be valid.
    refine ⟨max M (max (K - i) (K + i)), ?_⟩
    intro x hx
    have h₁ := hM x (by omega)
    have h₂ := hK (x + i) (by omega)
    rw [show x + i + (j - i) = x + j by omega] at h₂
    exact h₁.trans h₂
  obtain ⟨N, hN⟩ := hone
  constructor
  · have hright (x : ℤ) (hx : N ≤ x) : N ∈ s ↔ x ∈ s := by
      induction x, hx using Int.leInduction with
      | base => exact Iff.rfl
      | succ y hy ih => exact ih.trans (hN y (Or.inl hy))
    by_cases h : N ∈ s
    · right
      refine ⟨N, ?_⟩
      intro x hx
      exact le_of_not_gt fun hgt => hx ((hright x hgt.le).mp h)
    · left
      refine ⟨N, ?_⟩
      intro x hx
      exact le_of_not_gt fun hgt => h ((hright x hgt.le).mpr hx)
  · have hleft (x : ℤ) (hx : x ≤ -N) : -N ∈ s ↔ x ∈ s := by
      induction x, hx using Int.leInductionDown with
      | base => exact Iff.rfl
      | pred y hy ih =>
        have hstep := hN (y - 1) (Or.inr (by omega))
        rw [sub_add_cancel] at hstep
        exact ih.trans hstep.symm
    by_cases h : -N ∈ s
    · right
      refine ⟨-N, ?_⟩
      intro x hx
      exact le_of_not_gt fun hlt => hx ((hleft x hlt.le).mp h)
    · left
      refine ⟨-N, ?_⟩
      intro x hx
      exact le_of_not_gt fun hlt => h ((hleft x hlt.le).mpr hx)

end Dpp
