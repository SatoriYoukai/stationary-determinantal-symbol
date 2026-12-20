import Dpp.PME

/-!
The nonzero Fourier modes generate a subgroup of the integers. Work on that
subgroup in its own coordinates, then extend a character by taking a root.
-/

namespace Dpp

open Filter

private theorem scaled_conn {a : ℤ → ℂ} (ha : SymmSeq a)
    {d : ℤ} (hd : d ≠ 0)
    (hc : AddSubgroup.closure {k | a k ≠ 0} = AddSubgroup.zmultiples d) :
    Conn (toe (fun k => a (d * k))) := by
  intro s hs ht
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  by_contra h
  have keep (k : ℤ) (hk : a (d * k) ≠ 0) (i : ℤ) (hi : i ∈ s) : i + k ∈ s := by
    by_contra hj
    apply h
    refine ⟨i, hi, i + k, hj, ?_⟩
    simpa only [toe, add_sub_cancel_left] using hk
  -- Every displacement in the generated subgroup lifts to a translation
  -- preserving membership in s.
  have liftShift (n : ℤ) (hn : n ∈ AddSubgroup.closure {k | a k ≠ 0}) :
      ∃ k : ℤ, n = d * k ∧ ∀ i : ℤ, i ∈ s ↔ i + k ∈ s := by
    induction hn using AddSubgroup.closure_induction with
    | mem x hx =>
      have hxc : x ∈ AddSubgroup.closure {k | a k ≠ 0} := AddSubgroup.subset_closure hx
      rw [hc, Int.mem_zmultiples_iff] at hxc
      obtain ⟨k, rfl⟩ := hxc
      change a (d * k) ≠ 0 at hx
      refine ⟨k, rfl, fun i => ⟨keep k hx i, ?_⟩⟩
      intro hi
      have hneg : a (d * -k) ≠ 0 := by
        rw [mul_neg, ha (d * k), star_ne_zero]
        exact hx
      simpa only [show i + k + -k = i by omega] using keep (-k) hneg (i + k) hi
    | zero => exact ⟨0, by simp, fun i => by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨k, rfl, hk⟩ := ihx
      obtain ⟨l, rfl, hl⟩ := ihy
      refine ⟨k + l, (mul_add d k l).symm, fun i => ?_⟩
      rw [← add_assoc]
      exact (hk i).trans (hl (i + k))
    | neg x _ ih =>
      obtain ⟨k, rfl, hk⟩ := ih
      refine ⟨-k, (mul_neg d k).symm, fun i => ?_⟩
      simpa only [show i + -k + k = i by omega] using (hk (i + -k)).symm
  have hm : d * (v - u) ∈ AddSubgroup.closure {k | a k ≠ 0} := by
    rw [hc, Int.mem_zmultiples_iff]
    exact ⟨v - u, rfl⟩
  obtain ⟨k, he, hk⟩ := liftShift _ hm
  have he' : v - u = k := mul_left_cancel₀ hd he
  subst k
  change v ∉ s at hv
  apply hv
  simpa only [show u + (v - u) = v by omega] using (hk u).mp hu

private theorem lift_orbit {a b : ℤ → ℂ} {d : ℕ} (hd : 0 < d)
    (hout : ∀ n : ℤ, ¬ (d : ℤ) ∣ n → a n = 0 ∧ b n = 0)
    (h : Orbit (fun k => a (d * k)) (fun k => b (d * k))) :
    Orbit a b := by
  obtain ⟨z, hz, hor⟩ := h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hd
  have hw' : ‖w‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp
    rw [← norm_pow, hw, hz]
  have hp (k : ℤ) : w ^ ((d : ℤ) * k) = z ^ k := by
    rw [zpow_mul, zpow_natCast, hw]
  refine ⟨w, hw', ?_⟩
  rcases hor with h | h
  · left
    intro n
    by_cases hn : (d : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [hp]
      exact h k
    · obtain ⟨ha, hb⟩ := hout n hn
      rw [ha, hb, mul_zero]
  · right
    intro n
    by_cases hn : (d : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [hp]
      exact h k
    · obtain ⟨ha, hb⟩ := hout n hn
      rw [ha, hb, star_zero, mul_zero]

/-- A result for connected kernels implies the same result without
any assumption on the support, including purely diagonal kernels. -/
theorem reduce_to_conn
    (H : ∀ {a b : ℤ → ℂ}, SymmSeq a → SymmSeq b → Decay a → Decay b →
      PME (toe a) (toe b) → Conn (toe a) → Conn (toe b) → Orbit a b)
    {a b : ℤ → ℂ} (ha : SymmSeq a) (hb : SymmSeq b)
    (da : Decay a) (db : Decay b) (hp : PME (toe a) (toe b)) : Orbit a b := by
  have hz (n : ℤ) : a n = 0 ↔ b n = 0 := by
    have he := hp.modulus 0 n
    simp only [toe, sub_zero, zero_sub, ha n, hb n] at he
    simpa only [mul_eq_zero, star_eq_zero, or_self] using
      (show a n * star (a n) = 0 ↔ b n * star (b n) = 0 by rw [he])
  obtain ⟨d, hc⟩ : ∃ d : ℕ,
      AddSubgroup.closure {k | a k ≠ 0} = AddSubgroup.zmultiples (d : ℤ) := by
    obtain ⟨m, hm⟩ := Int.subgroup_cyclic (AddSubgroup.closure {k | a k ≠ 0})
    exact ⟨m.natAbs, by rw [Int.zmultiples_natAbs, AddSubgroup.zmultiples_eq_closure, hm]⟩
  have hout (n : ℤ) (hn : ¬ (d : ℤ) ∣ n) : a n = 0 ∧ b n = 0 := by
    have haz : a n = 0 := by
      by_contra h
      have hm : n ∈ AddSubgroup.closure {k | a k ≠ 0} := AddSubgroup.subset_closure h
      rw [hc, Int.mem_zmultiples_iff] at hm
      exact hn hm
    exact ⟨haz, (hz n).mp haz⟩
  by_cases hzero : d = 0
  · subst d
    refine ⟨1, norm_one, Or.inl ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      simpa [toe] using (hp.diag 0).symm
    · obtain ⟨ha0, hb0⟩ := hout n (by simpa using hn)
      rw [ha0, hb0, mul_zero]
  have hd : 0 < d := Nat.pos_of_ne_zero hzero
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have ht : Tendsto (fun n : ℤ => (d : ℤ) * n) atTop atTop :=
    Tendsto.const_mul_atTop' hd' tendsto_id
  have hcb : AddSubgroup.closure {k | b k ≠ 0} = AddSubgroup.zmultiples (d : ℤ) := by
    have hs : {k | b k ≠ 0} = {k | a k ≠ 0} := by
      ext k
      exact (hz k).not.symm
    rw [hs, hc]
  apply lift_orbit hd hout
  apply H
  · intro k
    simpa only [mul_neg] using ha (d * k)
  · intro k
    simpa only [mul_neg] using hb (d * k)
  · exact Tendsto.comp da ht
  · exact Tendsto.comp db ht
  · intro ι _ _ x
    simpa only [toe, mul_sub] using hp ι (fun i => (d : ℤ) * x i)
  · exact scaled_conn ha hd'.ne' hc
  · exact scaled_conn hb hd'.ne' hcb

end Dpp
