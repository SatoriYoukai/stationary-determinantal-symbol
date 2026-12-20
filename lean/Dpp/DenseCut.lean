import Dpp.Basic

/-! A nonsingular update preserves connectivity and absence of rank-one cuts.
The arguments work for directed kernels and arbitrary subsets of the integers. -/

namespace Dpp

variable {K : Kernel} {z : ℤ} {t : ℝ}

-- The pivot row and column are both scaled by 1 - t K(z,z).
private theorem undoUpdate (hd : 1 - (t : ℂ) * K z z ≠ 0) :
    ∃ c : ℂ, ∀ i j, K i j = update K z t i j +
      c * update K z t i z * update K z t z j := by
  refine ⟨(t : ℂ) / (1 - (t : ℂ) * K z z) ^ 2, ?_⟩
  intro i j
  simp only [update]
  field_simp [hd]
  ring

theorem Conn.update (h : Conn K) (hd : 1 - (t : ℂ) * K z z ≠ 0) :
    Conn (Dpp.update K z t) := by
  intro s hs hsc
  obtain ⟨i, hi, j, hj, hij⟩ := h s hs hsc
  by_contra hzero
  have hz (x : ℤ) (hx : x ∈ s) (y : ℤ) (hy : y ∉ s) : Dpp.update K z t x y = 0 := by
    by_contra hxy
    exact hzero ⟨x, hx, y, hy, hxy⟩
  obtain ⟨c, hr⟩ := undoUpdate hd
  apply hij
  rw [hr i j, hz i hi j hj]
  by_cases hzs : z ∈ s
  · rw [hz z hzs j hj, mul_zero, add_zero]
  · rw [hz i hi z hzs, mul_zero, zero_mul, add_zero]

theorem NoCut.update (h : NoCut K) (hd : 1 - (t : ℂ) * K z z ≠ 0) :
    NoCut (Dpp.update K z t) := by
  intro s hcut
  obtain ⟨hs, hsc, hm⟩ := hcut
  obtain ⟨c, hr⟩ := undoUpdate hd
  apply h s
  refine ⟨hs, hsc, ?_⟩
  intro i hi j hj k hk l hl
  rw [hr i k, hr j l, hr i l, hr j k]
  have h₀ := hm i hi j hj k hk l hl
  by_cases hz : z ∈ s
  · -- Recover by adding multiples of row z.
    have h₁ := hm z hz j hj k hk l hl
    have h₂ := hm i hi z hz k hk l hl
    linear_combination h₀ + (c * Dpp.update K z t i z) * h₁ + (c * Dpp.update K z t j z) * h₂
  · -- Recover by adding multiples of column z.
    have h₁ := hm i hi j hj z hz l hl
    have h₂ := hm i hi j hj k hk z hz
    linear_combination h₀ + (c * Dpp.update K z t z k) * h₁ + (c * Dpp.update K z t z l) * h₂

end Dpp
