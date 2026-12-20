import Dpp.Cycles
import Dpp.Dense
import Dpp.Phase
import Dpp.Update

namespace Dpp

open Filter Topology

/-- Two failures of the two orientations persist under sufficiently small
simultaneous updates. On their combined support genericity rules them out. -/
theorem noCut_cycles {K L : Kernel} (hK : Herm K) (hL : Herm L)
    (hp : PME K L) (hc : Conn K) (hn : NoCut K) :
    SameCycles K L ∨ SameCycles (star K) L := by
  classical
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  unfold SameCycles at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨i, is, hi⟩ := h₁
  obtain ⟨j, js, hj⟩ := h₂
  let S := insert i (insert j (is.toFinset ∪ js.toFinset))
  let P : Kernel → Kernel → Prop := fun A B =>
    Herm A ∧ Herm B ∧ PME A B ∧
    path A i is i ≠ path B i is i ∧ path (star A) j js j ≠ path B j js j
  have hP : ∀ A B z, P A B → ∀ᶠ t : ℝ in 𝓝 0, P (update A z t) (update B z t) := by
    rintro A B z ⟨ha, hb, hm, ei, ej⟩
    have ca := update_continuous A z
    have cb := update_continuous B z
    have fi := path_continuous i is i
    have fj := path_continuous j js j
    have ti := (ContinuousAt.ne_iff_eventually_ne (x := (0 : ℝ))
      (fi.comp ca).continuousAt (fi.comp cb).continuousAt).mp (by simpa using ei)
    have tj := (ContinuousAt.ne_iff_eventually_ne (x := (0 : ℝ))
      (fj.comp ca.star).continuousAt (fj.comp cb).continuousAt).mp (by simpa using ej)
    filter_upwards [ti, tj] with t tui tuj
    exact ⟨ha.update z t, hb.update z t, hm.update z t, tui, tuj⟩
  obtain ⟨A, B, ⟨ha, hb, hm, ei, ej⟩, hg⟩ :=
    dense_on K L hc hn S P hP ⟨hK, hL, hp, hi, hj⟩
  rcases phase ha hb hm hg with htri | htri
  · apply ei
    exact htri.loop hg.1 hm.diag hm.modulus i (by simp [S]) is
      (fun k hk => by simp [S, hk])
  · apply ej
    exact htri.loop (fun x hx y hy hxy => star_ne_zero.mpr (hg.1 x hx y hy hxy))
      (fun x => (ha.star_eq x x).trans (hm.diag x)) (hm.modulus.conj_left ha)
      j (by simp [S]) js (fun k hk => by simp [S, hk])

end Dpp
