import Dpp.Basic

/-!
Weighted triangle variables satisfy two trace identities.  Flipping just one
non-real variable forces the sum and product of the other two to be real.
The alternative of a conjugate pair is excluded by the disjoint minors.
-/

namespace Dpp.Phase

private theorem remaining_real (x y z : ℂ) (hx : x ≠ star x) (hyz : y ≠ star z)
    (hp : (x - star x) * (y * z - star y * star z) = 0)
    (hs : (x - star x) * (y + z - (star y + star z)) = 0) :
    y = star y ∧ z = star z := by
  have hp' := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hx)
  have hs' := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hx)
  have h : (y - star y) * (y - star z) = 0 := by
    linear_combination y * hs' - hp'
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hyz))
  exact ⟨hy, by linear_combination hs' - hy⟩

set_option maxHeartbeats 900000 in
theorem scalar_sync (x y z X Y Z : ℂ)
    (hxy : x ≠ star y) (hyz : y ≠ star z)
    (hX : X = x ∨ X = star x) (hY : Y = y ∨ Y = star y)
    (hZ : Z = z ∨ Z = star z)
    (hp : x * y * z + star (x * y * z) = X * Y * Z + star (X * Y * Z))
    (hs : x * y + y * z + z * x + star (x * y + y * z + z * x) =
      X * Y + Y * Z + Z * X + star (X * Y + Y * Z + Z * X)) :
    (X = x ∧ Z = z) ∨ (X = star x ∧ Z = star z) := by
  by_cases hx : x = star x
  · have ex : X = x := hX.elim id (fun e => e.trans hx.symm)
    exact hZ.imp (fun e => ⟨ex, e⟩) (fun e => ⟨ex.trans hx, e⟩)
  by_cases hz : z = star z
  · have ez : Z = z := hZ.elim id (fun e => e.trans hz.symm)
    exact hX.imp (fun e => ⟨e, ez⟩) (fun e => ⟨e, ez.trans hz⟩)
  have badX (p : (x - star x) * (y * z - star y * star z) = 0)
      (s : (x - star x) * (y + z - (star y + star z)) = 0) : False :=
    hz (remaining_real x y z hx hyz p s).2
  have badZ (p : (z - star z) * (x * y - star x * star y) = 0)
      (s : (z - star z) * (x + y - (star x + star y)) = 0) : False :=
    hx (remaining_real z x y hz hxy p s).1
  rcases hX with eX | eX <;> rcases hZ with eZ | eZ
  · exact Or.inl ⟨eX, eZ⟩
  · exfalso
    rcases hY with eY | eY <;>
      simp only [eX, eY, eZ, star_add, star_mul', star_star] at hp hs
    · exact badZ (by linear_combination hp) (by linear_combination hs)
    · exact badX (by linear_combination hp) (by linear_combination hs)
  · exfalso
    rcases hY with eY | eY <;>
      simp only [eX, eY, eZ, star_add, star_mul', star_star] at hp hs
    · exact badX (by linear_combination hp) (by linear_combination hs)
    · exact badZ (by linear_combination hp) (by linear_combination hs)
  · exact Or.inr ⟨eX, eZ⟩

end Dpp.Phase
