import Dpp.Basic

/-! Fourier analysis on the circle with normalized Haar measure. -/

noncomputable section

namespace Dpp

open AddCircle Filter MeasureTheory Topology
open scoped ComplexConjugate

private theorem symbol_memLp {f : AddCircle (1 : ℝ) → ℝ}
    (hf : AEMeasurable f haarAddCircle)
    (bf : ∀ᵐ t ∂haarAddCircle, f t ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun t => (f t : ℂ)) 2 haarAddCircle := by
  refine MemLp.of_bound hf.complex_ofReal.aestronglyMeasurable 1 ?_
  filter_upwards [bf] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact ht.2

private theorem symbol_symm (f : AddCircle (1 : ℝ) → ℝ) :
    SymmSeq (fourierCoeff (fun t => (f t : ℂ))) := by
  intro n
  simp only [fourierCoeff, smul_eq_mul, Complex.star_def, ← integral_conj, map_mul,
    Complex.conj_ofReal, ← fourier_neg]

/-- Parseval implies decay even for symbols without a continuous representative. -/
private theorem coeff_decay {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 haarAddCircle) : Decay (fourierCoeff f) := by
  have hs := (hasSum_sq_fourierCoeff (hf.toLp f)).summable.tendsto_cofinite_zero
  rw [fourierCoeff_congr_ae hf.coeFn_toLp] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (hs.mono_left atTop_le_cofinite).sqrt

private theorem coeff_unique {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle)
    (h : ∀ n, fourierCoeff f n = fourierCoeff g n) :
    f =ᵐ[haarAddCircle] g := by
  have sf := hasSum_fourier_series_L2 (hf.toLp f)
  have sg := hasSum_fourier_series_L2 (hg.toLp g)
  rw [fourierCoeff_congr_ae hf.coeFn_toLp, funext h] at sf
  rw [fourierCoeff_congr_ae hg.coeFn_toLp] at sg
  exact (hf.toLp_eq_toLp_iff hg).mp (sf.unique sg)

theorem coeff_shift (f : AddCircle (1 : ℝ) → ℂ) (a : AddCircle (1 : ℝ)) (n : ℤ) :
    fourierCoeff (fun t => f (a + t)) n = fourier n a * fourierCoeff f n := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_add_left_eq_self (fun t => fourier (-n) t * f (a + t)) (-a),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have e : (-n) • (-a + t) = n • a + (-n) • t := by
    rw [smul_add, smul_neg, neg_smul, neg_neg]
  simp only [add_neg_cancel_left, fourier_apply, e, toCircle_add, Circle.coe_mul, mul_assoc]

theorem coeff_flip (f : AddCircle (1 : ℝ) → ℂ) (n : ℤ) :
    fourierCoeff (fun t => f (-t)) n = fourierCoeff f (-n) := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_neg_eq_self (fun t => fourier (-n) t * f (-t)) haarAddCircle]
  simp only [fourier_apply, smul_neg, neg_smul, neg_neg]

private theorem unit_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ a : AddCircle (1 : ℝ), ∀ n : ℤ, fourier n a = z ^ n := by
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨a, ha⟩ := (homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective u
  rw [homeomorphCircle_apply] at ha
  refine ⟨a, fun n => ?_⟩
  simp only [fourier_apply, toCircle_zsmul, ha]
  exact Circle.coe_zpow u n

/-- Reduction of the symbol question to the two possible phase relations for sequences. -/
theorem lyons_steif
    (H : ∀ {a b : ℤ → ℂ}, SymmSeq a → SymmSeq b → Decay a → Decay b → Minors a b → Orbit a b)
    {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : AEMeasurable f haarAddCircle) (hg : AEMeasurable g haarAddCircle)
    (bf : ∀ᵐ t ∂haarAddCircle, f t ∈ Set.Icc (0 : ℝ) 1)
    (bg : ∀ᵐ t ∂haarAddCircle, g t ∈ Set.Icc (0 : ℝ) 1)
    (h : Minors (fourierCoeff (fun t => (f t : ℂ))) (fourierCoeff (fun t => (g t : ℂ)))) :
    ∃ a : AddCircle (1 : ℝ), (∀ᵐ t ∂haarAddCircle, g t = f (a + t)) ∨
      (∀ᵐ t ∂haarAddCircle, g t = f (a - t)) := by
  have F := symbol_memLp hf bf
  have G := symbol_memLp hg bg
  obtain ⟨z, hz, horb⟩ := H (symbol_symm f) (symbol_symm g) (coeff_decay F) (coeff_decay G) h
  obtain ⟨a, ha⟩ := unit_phase hz
  rcases horb with hpos | hneg
  · refine ⟨a, Or.inl ?_⟩
    have heq := coeff_unique G (F.comp_measurePreserving (measurePreserving_add_left haarAddCircle a))
      (fun n => (hpos n).trans (by rw [← ha n]; exact (coeff_shift (fun t => (f t : ℂ)) a n).symm))
    filter_upwards [heq] with t ht
    exact Complex.ofReal_injective ht
  · refine ⟨-a, Or.inr ?_⟩
    have Fr := F.comp_measurePreserving (Measure.measurePreserving_neg haarAddCircle)
    have heq := coeff_unique G (Fr.comp_measurePreserving (measurePreserving_add_left haarAddCircle a))
      (fun n => (hneg n).trans (by
        rw [← ha n, ← symbol_symm f n, ← coeff_flip]
        exact (coeff_shift (fun t => (f (-t) : ℂ)) a n).symm))
    filter_upwards [heq] with t ht
    rw [show -a - t = -(a + t) by abel]
    exact Complex.ofReal_injective ht

end Dpp
