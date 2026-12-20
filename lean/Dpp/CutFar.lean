import Mathlib

namespace Dpp

open Filter Topology in
theorem cutFar {a : ℤ → ℂ} {s : Set ℤ}
    (hs : ∀ d : ℤ, ‖a (-d)‖ = ‖a d‖)
    (hd : Tendsto a atTop (𝓝 0))
    (hc : ∀ x y u v : ℤ, x ∈ s → y ∈ s → u ∉ s → v ∉ s →
      ‖a (u - x)‖ * ‖a (v - y)‖ = ‖a (v - x)‖ * ‖a (u - y)‖)
    (hp : ∃ M : ℝ, 0 < M ∧ ∀ d : ℤ, d ≠ 0 → ‖a d‖ ≤ M) :
    ∀ d : ℤ, a d ≠ 0 → ∃ N : ℤ, ∀ i : ℤ, (N ≤ i ∨ i ≤ -N) →
      (i ∈ s ↔ i + d ∈ s) := by
  obtain ⟨M, hM, hb⟩ := hp
  have forward : ∀ t : ℤ, 0 < ‖a t‖ → ∃ N : ℤ, ∀ y : ℤ,
      (N ≤ y ∨ y ≤ -N) → y ∈ s → y + t ∈ s := by
    intro t ht
    by_cases cross : ∃ x : ℤ, x ∈ s ∧ x + t ∉ s
    · obtain ⟨x, hx, hxt⟩ := cross
      have ev : ∀ᶠ k in atTop, ‖a k‖ < ‖a t‖ * ‖a t‖ / M := by
        simpa only [dist_zero_right] using
          (Metric.tendsto_nhds.mp hd _ (div_pos (mul_pos ht ht) hM))
      obtain ⟨K, hK⟩ := eventually_atTop.1 ev
      refine ⟨max (K + x - t) (K - x + t), ?_⟩
      intro y hy hym
      by_contra hyt
      have small : ‖a (y + t - x)‖ < ‖a t‖ * ‖a t‖ / M := by
        rcases hy with hy | hy
        · exact hK _ (by omega)
        · rw [← hs (y + t - x)]
          exact hK _ (by omega)
      have nz : x + t - y ≠ 0 := by
        intro he
        exact hxt (by rw [sub_eq_zero.mp he]; exact hym)
      have eqn := hc x y (x + t) (y + t) hx hym hxt hyt
      rw [add_sub_cancel_left, add_sub_cancel_left] at eqn
      exact (ne_of_lt ((mul_le_mul_of_nonneg_left (hb _ nz)
        (norm_nonneg (a (y + t - x)))).trans_lt ((lt_div_iff₀ hM).mp small))) eqn.symm
    · refine ⟨0, ?_⟩
      intro y _ hy
      by_contra h
      exact cross ⟨y, hy, h⟩
  intro d hd0
  have hpos : 0 < ‖a d‖ := norm_pos_iff.mpr hd0
  obtain ⟨P, hP⟩ := forward d hpos
  obtain ⟨Q, hQ⟩ := forward (-d) (by rw [hs]; exact hpos)
  refine ⟨max P (max (Q - d) (Q + d)), ?_⟩
  intro i hi
  constructor
  · exact hP i (by omega)
  · intro h
    have back := hQ (i + d) (by omega) h
    rwa [add_neg_cancel_right] at back

end Dpp
