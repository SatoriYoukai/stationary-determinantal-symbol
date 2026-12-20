import Dpp.Basic

noncomputable section

namespace Dpp

/-- The numerator of the entry obtained by eliminating the pivot at `(i, k)`. -/
def pivotDet (K : Kernel) (i k x y : ℤ) : ℂ :=
  K i k * K x y - K x k * K i y

@[simp] theorem pivotDet_pivotRow (K : Kernel) (i k y : ℤ) :
    pivotDet K i k i y = 0 := by
  simp [pivotDet]

@[simp] theorem pivotDet_pivotCol (K : Kernel) (i k x : ℤ) :
    pivotDet K i k x k = 0 := by
  exact sub_eq_zero.mpr (mul_comm (K i k) (K x k))

/-- A rank-one update acts on pivot-eliminated entries by a rank-one update
after clearing the old and new pivot denominators. -/
theorem pivotDet_update (K : Kernel) (i k x z y : ℤ) (t : ℝ) :
    K i k * pivotDet (update K z t) i k x y =
      update K z t i k * pivotDet K i k x y -
        (t : ℂ) * pivotDet K i k x z * pivotDet K i k z y := by
  unfold pivotDet update
  ring

/-- A nonzero two-edge path produces a direct edge after updating at its middle vertex
if the direct entry was zero. -/
theorem pivotDet_update_ne_zero {K : Kernel} {i k x z y : ℤ} {t : ℝ}
    (ht : t ≠ 0) (hxz : pivotDet K i k x z ≠ 0) (hzy : pivotDet K i k z y ≠ 0)
    (hxy : pivotDet K i k x y = 0) : pivotDet (update K z t) i k x y ≠ 0 := by
  intro hzero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h := pivotDet_update K i k x z y t
  simp only [hzero, hxy, mul_zero, zero_sub] at h
  exact (mul_ne_zero (mul_ne_zero htC hxz) hzy) (neg_eq_zero.mp h.symm)

/-- Failure of reachability after eliminating a nonzero pivot would give a cut.
The reachable side is enlarged by the pivot row and excludes the pivot column. -/
theorem pivotTransGen_of_noCut {K : Kernel} {i k x y : ℤ}
    (hn : NoCut K) (hp : K i k ≠ 0) (hik : i ≠ k)
    (hxi : x ≠ i) (hxk : x ≠ k) (hyi : y ≠ i) (hyk : y ≠ k) (hxy : x ≠ y) :
    Relation.TransGen (fun a b => pivotDet K i k a b ≠ 0) x y := by
  classical
  by_contra hpath
  let r : ℤ → ℤ → Prop := fun a b => pivotDet K i k a b ≠ 0
  let s : Set ℤ := {a | a = i ∨ (a ≠ k ∧ Relation.ReflTransGen r x a)}
  have hi : i ∈ s := Or.inl rfl
  have hx : x ∈ s := Or.inr ⟨hxk, Relation.ReflTransGen.refl⟩
  have hk : k ∉ s := by
    intro hk
    rcases hk with h | ⟨h, _⟩
    · exact hik h.symm
    · exact h rfl
  have hy : y ∉ s := by
    intro hy
    rcases hy with h | ⟨_, h⟩
    · exact hyi h
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
      · exact hxy h.symm
      · exact hpath h
  have hfactor (a b : ℤ) (ha : a ∈ s) (hb : b ∉ s) :
      K i k * K a b = K a k * K i b := by
    apply sub_eq_zero.mp
    change pivotDet K i k a b = 0
    rcases ha with he | ⟨_, ha⟩
    · rw [he, pivotDet_pivotRow]
    by_cases hbk : b = k
    · subst b
      exact pivotDet_pivotCol K i k a
    by_contra hab
    exact hb (Or.inr ⟨hbk, ha.tail hab⟩)
  apply hn s
  refine ⟨⟨i, hi, x, hx, hxi.symm⟩, ⟨k, hk, y, hy, hyk.symm⟩, ?_⟩
  intro a ha b hb c hc d hd
  apply mul_left_cancel₀ (mul_ne_zero hp hp)
  calc
    (K i k * K i k) * (K a c * K b d) = (K i k * K a c) * (K i k * K b d) := by ring
    _ = (K a k * K i c) * (K b k * K i d) := by rw [hfactor a c ha hc, hfactor b d hb hd]
    _ = (K a k * K i d) * (K b k * K i c) := by ring
    _ = (K i k * K a d) * (K i k * K b c) := by rw [hfactor a d ha hd, hfactor b c hb hc]
    _ = (K i k * K i k) * (K a d * K b c) := by ring

end Dpp
