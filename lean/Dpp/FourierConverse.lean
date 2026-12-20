import Dpp.Fourier

/-! Translation acts by diagonal similarity and reflection by transposition. -/

noncomputable section

namespace Dpp

open AddCircle MeasureTheory

private theorem shift_minors (f : AddCircle (1 : ℝ) → ℂ) (a : AddCircle (1 : ℝ)) :
    Minors (fourierCoeff f) (fourierCoeff (fun t => f (a + t))) := by
  intro m _ x _
  let A := Matrix.of fun i j => fourierCoeff f (x j - x i)
  let L := Matrix.diagonal fun i => fourier (-(x i)) a
  let R := Matrix.diagonal fun i => fourier (x i) a
  have hLR : L * R = 1 := by
    simp only [L, R, Matrix.diagonal_mul_diagonal, ← fourier_add, neg_add_cancel,
      fourier_zero, Matrix.diagonal_one]
  have hB : (Matrix.of fun i j => fourierCoeff (fun t => f (a + t)) (x j - x i)) =
      L * A * R := by
    apply Matrix.ext
    intro i j
    simp only [A, L, R, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, coeff_shift,
      sub_eq_add_neg, fourier_add]
    ring
  change A.det = _
  rw [hB, Matrix.det_mul_right_comm, hLR, one_mul]

private theorem flip_minors (f : AddCircle (1 : ℝ) → ℂ) :
    Minors (fourierCoeff f) (fourierCoeff (fun t => f (-t))) := by
  intro m _ x _
  let A := Matrix.of fun i j => fourierCoeff f (x j - x i)
  have hB : (Matrix.of fun i j => fourierCoeff (fun t => f (-t)) (x j - x i)) =
      Matrix.transpose A := by
    apply Matrix.ext
    intro i j
    simp only [A, Matrix.of_apply, Matrix.transpose_apply, coeff_flip, neg_sub]
  change A.det = _
  rw [hB, Matrix.det_transpose]

/-- The converse uses no extra regularity of the representatives. -/
theorem lyons_steif_converse {f g : AddCircle (1 : ℝ) → ℝ}
    (h : ∃ a : AddCircle (1 : ℝ), (∀ᵐ t ∂haarAddCircle, g t = f (a + t)) ∨
      (∀ᵐ t ∂haarAddCircle, g t = f (a - t))) :
    Minors (fourierCoeff (fun t => (f t : ℂ))) (fourierCoeff (fun t => (g t : ℂ))) := by
  obtain ⟨a, hpos | hneg⟩ := h
  · have e : (fun t => (g t : ℂ)) =ᵐ[haarAddCircle] (fun t => (f (a + t) : ℂ)) := by
      filter_upwards [hpos] with t ht
      rw [ht]
    rw [fourierCoeff_congr_ae e]
    exact shift_minors (fun t => (f t : ℂ)) a
  · have e : (fun t => (g t : ℂ)) =ᵐ[haarAddCircle] (fun t => (f (-(-a + t)) : ℂ)) := by
      filter_upwards [hneg] with t ht
      rw [ht, show a - t = -(-a + t) by abel]
    rw [fourierCoeff_congr_ae e]
    intro m hm x hx
    exact (flip_minors (fun t => (f t : ℂ)) m hm x hx).trans
      (shift_minors (fun t => (f (-t) : ℂ)) (-a) m hm x hx)

end Dpp
