import Dpp.PME

namespace Dpp

private theorem triangle_choice {x y : ℂ}
    (ht : x + star x = y + star y) (hn : x * star x = y * star y) :
    x = y ∨ star x = y := by
  have h : (x - y) * (star x - y) = 0 := by
    calc
      _ = x * star x - (x + star x) * y + y ^ 2 := by ring
      _ = 0 := by rw [hn, ht]; ring
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Once the triangle orientation is fixed, the phase at index one also
relates the common ratios. Neither ratio needs to be nonzero. -/
private theorem geometric_twist {a b : ℤ → ℂ} (ha : SymmSeq a) (hb : SymmSeq b)
    (h₀ : a 0 = b 0) (h₁ : a 1 * star (a 1) = b 1 * star (b 1))
    (ht : a 1 * a 1 * star (a 2) = b 1 * b 1 * star (b 2))
    (ga : a 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, a ((n : ℤ) + 1) = a 1 * r ^ n)
    (gb : b 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, b ((n : ℤ) + 1) = b 1 * r ^ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ n : ℤ, b n = z ^ n * a n := by
  obtain ⟨hx, r, hr⟩ := ga
  obtain ⟨hy, s, hs⟩ := gb
  let z := b 1 / a 1
  have hz : z * a 1 = b 1 := div_mul_cancel₀ _ hx
  have hu : z * star z = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hx (star_ne_zero.mpr hx))
    calc
      _ = (z * a 1) * star (z * a 1) := by rw [star_mul]; ring
      _ = _ := by rw [hz, one_mul, h₁]
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg z) (zero_le_one : (0 : ℝ) ≤ 1)).mp
    simpa only [norm_mul, norm_star, norm_one, sq, one_mul] using congrArg norm hu
  have ha₂ : a 2 = a 1 * r := by
    simpa only [Nat.cast_one, show (1 : ℤ) + 1 = 2 by decide, pow_one] using hr 1
  have hb₂ : b 2 = b 1 * s := by
    simpa only [Nat.cast_one, show (1 : ℤ) + 1 = 2 by decide, pow_one] using hs 1
  have hc : star (a 1) * r = star (b 1) * s := by
    apply mul_left_cancel₀ (mul_ne_zero hx (star_ne_zero.mpr hx))
    calc
      _ = star (a 1 * a 1 * star (a 2)) := by
        rw [ha₂]; simp only [star_mul, star_star]; ring
      _ = star (b 1 * b 1 * star (b 2)) := by rw [ht]
      _ = _ := by rw [h₁, hb₂]; simp only [star_mul, star_star]; ring
  have hs' : s = z * r := by
    apply mul_left_cancel₀ (star_ne_zero.mpr hy)
    calc
      _ = star (a 1) * r := hc.symm
      _ = z * star z * (star (a 1) * r) := by rw [hu, one_mul]
      _ = star (z * a 1) * (z * r) := by rw [star_mul]; ring
      _ = _ := by rw [hz]
  have hnat (n : ℕ) : b (n : ℤ) = z ^ (n : ℤ) * a (n : ℤ) := by
    rw [zpow_natCast]
    cases n with
    | zero => simpa using h₀.symm
    | succ n =>
      rw [Nat.cast_succ, hs n, hr n, hs', ← hz, mul_pow, pow_succ]
      ring
  have hpos (n : ℤ) (h : 0 ≤ n) : b n = z ^ n * a n := by
    simpa only [Int.toNat_of_nonneg h] using hnat n.toNat
  refine ⟨z, hn, fun n => ?_⟩
  rcases le_total 0 n with h | h
  · exact hpos n h
  · calc
      b n = star (b (-n)) := by rw [hb n, star_star]
      _ = z ^ n * a n := by
        rw [hpos (-n) (neg_nonneg.mpr h), star_mul, ha n, star_star, star_zpow₀,
          ← inv_eq_of_mul_eq_one_right hu, inv_zpow', neg_neg, mul_comm]

/-- Geometric positive tails are determined up to a character and reflection
by principal minors of orders at most three. -/
theorem geometric_orbit {a b : ℤ → ℂ} (ha : SymmSeq a) (hb : SymmSeq b)
    (hp : PME (toe a) (toe b))
    (ga : a 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, a ((n : ℤ) + 1) = a 1 * r ^ n)
    (gb : b 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, b ((n : ℤ) + 1) = b 1 * r ^ n) :
    Orbit a b := by
  have h₀ : a 0 = b 0 := by simpa [toe] using hp.diag 0
  have hm (n : ℤ) : a n * star (a n) = b n * star (b n) := by
    simpa only [toe, sub_zero, zero_sub, ha n, hb n] using hp.modulus 0 n
  let T (c : ℤ → ℂ) := c 1 * c 1 * star (c 2)
  have ht : T a + star (T a) = T b + star (T b) := by
    simpa only [T, tri, toe, sub_zero, zero_sub, show (2 : ℤ) - 1 = 1 by decide,
      ha 2, hb 2] using hp.tris ha.herm hb.herm 0 1 2
  have hn (c : ℤ → ℂ) :
      T c * star (T c) = (c 1 * star (c 1)) ^ 2 * (c 2 * star (c 2)) := by
    simp only [T, star_mul, star_star]
    ring
  have he : T a * star (T a) = T b * star (T b) := by
    rw [hn a, hn b, hm 1, hm 2]
  rcases triangle_choice ht he with h | h
  · obtain ⟨z, hz, hz'⟩ := geometric_twist ha hb h₀ (hm 1) h ga gb
    exact ⟨z, hz, Or.inl hz'⟩
  · let c : ℤ → ℂ := fun n => star (a n)
    have hc : SymmSeq c := by intro n; simp only [c, ha n]
    have hc₀ : c 0 = b 0 := by
      have hreal : a 0 = star (a 0) := by simpa only [neg_zero] using ha 0
      exact hreal.symm.trans h₀
    have hc₁ : c 1 * star (c 1) = b 1 * star (b 1) := by
      simp only [c, star_star]
      rw [mul_comm, hm 1]
    have hct : T c = T b := by
      refine Eq.trans ?_ h
      simp only [T, c, star_mul, star_star]
      ring
    obtain ⟨hx, r, hr⟩ := ga
    have gc : c 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, c ((n : ℤ) + 1) = c 1 * r ^ n := by
      refine ⟨star_ne_zero.mpr hx, star r, fun n => ?_⟩
      simp only [c, hr n, star_mul', star_pow]
    obtain ⟨z, hz, hz'⟩ := geometric_twist hc hb hc₀ hc₁ hct gc gb
    exact ⟨z, hz, Or.inr hz'⟩

end Dpp
