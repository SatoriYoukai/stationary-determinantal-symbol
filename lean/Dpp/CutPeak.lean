import Mathlib

namespace Dpp

open Filter Topology in
/-- The last positive index attaining the maximum norm away from zero. -/
theorem cutPeak {a : ℤ → ℂ} (hs : ∀ d : ℤ, ‖a (-d)‖ = ‖a d‖)
    (hd : Tendsto a atTop (𝓝 0)) (hn : ∃ d : ℤ, d ≠ 0 ∧ a d ≠ 0) :
    ∃ h : ℤ, 0 < h ∧ 0 < ‖a h‖ ∧
      (∀ d : ℤ, d ≠ 0 → ‖a d‖ ≤ ‖a h‖) ∧
      (∀ d : ℤ, h < d → ‖a d‖ < ‖a h‖) := by
  classical
  obtain ⟨d, hd0, hda⟩ := hn
  obtain ⟨k, hk, hka⟩ : ∃ k : ℤ, 0 < k ∧ 0 < ‖a k‖ := by
    by_cases hp : 0 < d
    · exact ⟨d, hp, norm_pos_iff.mpr hda⟩
    · refine ⟨-d, by omega, ?_⟩
      rw [hs d]
      exact norm_pos_iff.mpr hda
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ‖a k‖ hka
  have tail : ∀ j : ℤ, N ≤ j → ‖a j‖ < ‖a k‖ := by
    intro j hj
    simpa only [dist_zero_right] using hN j hj
  have hkN : k ≤ N := by
    by_contra h
    exact (lt_irrefl _) (tail k (by omega))
  let s := Finset.Icc (1 : ℤ) N
  have hks : k ∈ s := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
  obtain ⟨m, hms, hmax⟩ := Finset.exists_max_image s (fun j => ‖a j‖) ⟨k, hks⟩
  let t := s.filter (fun j => ‖a j‖ = ‖a m‖)
  have hmt : m ∈ t := Finset.mem_filter.mpr ⟨hms, rfl⟩
  let h := t.max' ⟨m, hmt⟩
  have hht : h ∈ t := Finset.max'_mem t ⟨m, hmt⟩
  have hhs : h ∈ s := (Finset.mem_filter.mp hht).1
  have hhm : ‖a h‖ = ‖a m‖ := (Finset.mem_filter.mp hht).2
  have hh : 0 < h := by
    have hlo := (Finset.mem_Icc.mp hhs).1
    omega
  have hkh : ‖a k‖ ≤ ‖a h‖ := by
    rw [hhm]
    exact hmax k hks
  have maximal : ∀ j : ℤ, 0 < j → ‖a j‖ ≤ ‖a h‖ := by
    intro j hj
    by_cases hjN : j ≤ N
    · rw [hhm]
      exact hmax j (Finset.mem_Icc.mpr ⟨by omega, hjN⟩)
    · exact (tail j (by omega)).le.trans hkh
  refine ⟨h, hh, hka.trans_le hkh, ?_, ?_⟩
  · intro j hj
    by_cases hjpos : 0 < j
    · exact maximal j hjpos
    · rw [← hs j]
      exact maximal (-j) (by omega)
  · intro j hhj
    by_cases hjN : j ≤ N
    · have hjpos := hh.trans hhj
      have hjs : j ∈ s := Finset.mem_Icc.mpr ⟨by omega, hjN⟩
      refine lt_of_le_of_ne (maximal j hjpos) ?_
      intro heq
      have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hjs, heq.trans hhm⟩
      exact (not_le_of_gt hhj) (Finset.le_max' t j hjt)
    · exact (tail j (by omega)).trans_le hkh

end Dpp
