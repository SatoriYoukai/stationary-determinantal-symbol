import Dpp.Basic

/-!
All return paths from a vertex acquire one common phase. A supported
displacement transports the phase with a multiplier independent of the
starting vertex. Connectivity then supplies a unit displacement, even if
the lag-one coefficient vanishes.
-/

namespace Dpp

theorem SameMod.norm_eq {K L : Kernel} (h : SameMod K L)
    (ha : Herm K) (hb : Herm L) (i j : ℤ) : ‖K i j‖ = ‖L i j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := congrArg (fun z : ℂ => ‖z‖) (h i j)
  rw [ha i j, hb i j] at he
  simpa only [sq, norm_mul, norm_star] using he

private def ReturnPhase (a b : ℤ → ℂ) (i : ℤ) (u : ℂ) : Prop :=
  ∀ ks, path (toe b) i ks 0 = u * path (toe a) i ks 0

private theorem phase_step {a b : ℤ → ℂ} {d x : ℤ} {w : ℂ}
    (hd : b d ≠ 0) (hx : ReturnPhase a b x w) :
    ReturnPhase a b (x + d) (w * (a d / b d)) := by
  intro ks
  have h := hx ((x + d) :: ks)
  change b (x + d - x) * path (toe b) (x + d) ks 0 =
    w * (a (x + d - x) * path (toe a) (x + d) ks 0) at h
  rw [add_sub_cancel_left] at h
  apply mul_left_cancel₀ hd
  rw [h]
  field_simp

theorem character {a b : ℤ → ℂ} (ha : SymmSeq a) (hb : SymmSeq b)
    (hc : Conn (toe a)) (hm : SameMod (toe a) (toe b))
    (h : SameCycles (toe a) (toe b)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ n : ℤ, b n = z ^ n * a n := by
  let s : Set ℤ := {d | ∃ u : ℂ, ‖u‖ = 1 ∧
    ∀ x w, ReturnPhase a b x w → ReturnPhase a b (x + d) (w * u)}
  have hzero : (0 : ℤ) ∈ s := by
    refine ⟨1, norm_one, fun x w hw => ?_⟩
    simpa only [add_zero, mul_one] using hw
  have hstep : (-1 : ℤ) ∈ s := by
    by_contra hnot
    obtain ⟨i, hi, j, hj, hij⟩ := hc s ⟨0, hzero⟩ ⟨-1, hnot⟩
    obtain ⟨u, hu, hshift⟩ := hi
    have hn : ‖a (j - i)‖ = ‖b (j - i)‖ := hm.norm_eq ha.herm hb.herm i j
    change a (j - i) ≠ 0 at hij
    have hbj : b (j - i) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [← hn]
      exact norm_ne_zero_iff.mpr hij
    apply hj
    refine ⟨u * (a (j - i) / b (j - i)), ?_, ?_⟩
    · rw [norm_mul, norm_div, hu, hn, div_self (norm_ne_zero_iff.mpr hbj), one_mul]
    · intro x w hw
      have hs := phase_step hbj (hshift x w hw)
      rw [show x + i + (j - i) = x + j by omega, mul_assoc] at hs
      exact hs
  obtain ⟨z, hz, hshift⟩ := hstep
  have hpow (n : ℕ) : ReturnPhase a b (-(n : ℤ)) (z ^ n) := by
    induction n with
    | zero =>
      intro ks
      simpa only [Nat.cast_zero, neg_zero, pow_zero, one_mul] using (h 0 ks).symm
    | succ n ih =>
      rw [pow_succ, show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + -1 by omega]
      exact hshift _ _ ih
  refine ⟨z, hz, ?_⟩
  intro n
  induction n using Int.negInduction with
  | nat n =>
    simpa only [path, toe, zero_sub, neg_neg, zpow_natCast] using hpow n []
  | neg ih n =>
    have hs : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    rw [hb (n : ℤ), ha (n : ℤ), ih n, star_mul, zpow_neg, zpow_natCast, star_pow, hs, inv_pow, mul_comm]

/-- A common orientation of all cycle products identifies the sequence. -/
theorem cycle_orbit {a b : ℤ → ℂ} (ha : SymmSeq a) (hb : SymmSeq b)
    (hc : Conn (toe a)) (hm : SameMod (toe a) (toe b))
    (h : SameCycles (toe a) (toe b) ∨ SameCycles (star (toe a)) (toe b)) :
    Orbit a b := by
  rcases h with h | h
  · obtain ⟨z, hz, he⟩ := character ha hb hc hm h
    exact ⟨z, hz, Or.inl he⟩
  · let c : ℤ → ℂ := fun n => star (a n)
    have hsym : SymmSeq c := by
      intro n
      exact congrArg star (ha n)
    have hconn : Conn (toe c) := by
      intro s hs ht
      obtain ⟨i, hi, j, hj, hij⟩ := hc s hs ht
      exact ⟨i, hi, j, hj, star_ne_zero.mpr hij⟩
    have hmod : SameMod (toe c) (toe b) := by
      intro i j
      change star (toe a i j) * star (toe a j i) = toe b i j * toe b j i
      rw [← ha.herm i j, ← ha.herm j i, mul_comm, hm i j]
    have hcyc : SameCycles (toe c) (toe b) := h
    obtain ⟨z, hz, he⟩ := character hsym hb hconn hmod hcyc
    exact ⟨z, hz, Or.inr he⟩

end Dpp
