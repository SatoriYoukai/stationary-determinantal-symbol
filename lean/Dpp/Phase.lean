import Dpp.PME
import Dpp.PhaseScalar
import Dpp.PhaseFour
import Dpp.PhaseGlue

/-!
## Synchronizing triangle orientations on a finite set

For the tetrahedron p,i,j,k, multiply each face based at p by the squared
modulus of the unused spoke. This clears denominators simultaneously in
the cubic and quadratic symmetric expressions.
-/

noncomputable section

namespace Dpp
namespace Phase

variable {K L : Kernel} {s : Finset ℤ}

private def wt (K : Kernel) (p i : ℤ) : ℂ := K p i * K i p
private def den (K : Kernel) (p i j k : ℤ) : ℂ := wt K p i * wt K p j * wt K p k
private def face (K : Kernel) (p i j k : ℤ) : ℂ := tri K p i j * wt K p k

private theorem wt_eq (h : PME K L) (p i : ℤ) : wt K p i = wt L p i :=
  h.modulus p i

private theorem wt_real (hK : Herm K) (p i : ℤ) : star (wt K p i) = wt K p i := by
  unfold wt
  rw [star_mul, ← hK i p, ← hK p i]

private theorem den_eq (h : PME K L) (p i j k : ℤ) : den K p i j k = den L p i j k := by
  simp only [den, wt_eq h]

private theorem den_real (hK : Herm K) (p i j k : ℤ) :
    star (den K p i j k) = den K p i j k := by
  simp only [den, star_mul', wt_real hK]

private theorem star_tri (hK : Herm K) (p i j : ℤ) :
    star (tri K p i j) = tri K p j i := by
  unfold tri
  rw [star_mul, star_mul, ← hK p i, ← hK i j, ← hK j p, mul_assoc]

private theorem tri_norm (hK : Herm K) (p i j : ℤ) :
    tri K p i j * star (tri K p i j) = wt K p i * wt K i j * wt K j p := by
  rw [star_tri hK]
  unfold tri wt
  ac_rfl

private theorem tri_choice (hK : Herm K) (hL : Herm L) (h : PME K L) (p i j : ℤ) :
    tri L p i j = tri K p i j ∨ tri L p i j = star (tri K p i j) := by
  have norm : tri K p i j * star (tri K p i j) = tri L p i j * star (tri L p i j) := by
    rw [tri_norm hK, tri_norm hL, wt_eq h, wt_eq h, wt_eq h]
  have e := h.tris hK hL p i j
  have q : (tri L p i j - tri K p i j) * (tri L p i j - star (tri K p i j)) = 0 := by
    linear_combination norm - tri L p i j * e
  exact (mul_eq_zero.mp q).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem face_choice (hK : Herm K) (hL : Herm L) (h : PME K L) (p i j k : ℤ) :
    face L p i j k = face K p i j k ∨ face L p i j k = star (face K p i j k) := by
  unfold face
  rw [← wt_eq h, star_mul', wt_real hK]
  exact (tri_choice hK hL h p i j).imp
    (fun e => congrArg (· * wt K p k) e) (fun e => congrArg (· * wt K p k) e)

private theorem prod_face (K : Kernel) (p i j k : ℤ) :
    face K p i j k * face K p j k i * face K p k i j =
      tri K i j k * den K p i j k ^ 2 := by
  simp only [face, den, wt, tri, pow_two]
  ac_rfl

private theorem sum_face (K : Kernel) (p i j k : ℤ) :
    face K p i j k * face K p j k i + face K p j k i * face K p k i j +
      face K p k i j * face K p i j k = quad K p i j k * den K p i j k := by
  simp only [face, den, wt, tri, quad, add_mul]
  congr 1
  · congr 1 <;> ac_rfl
  · ac_rfl

private theorem separated (hK : Herm K) (hg : GenericOn K s)
    {p i j k : ℤ} (hp : p ∈ s) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hpi : p ≠ i) (hpj : p ≠ j) (hpk : p ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    face K p i j k ≠ star (face K p j k i) := by
  intro he
  unfold face at he
  rw [star_mul', star_tri hK, wt_real hK] at he
  apply hg.2 i hi k hk j hj p hp hik hij hpi.symm hjk.symm hpk.symm hpj.symm
  have nz : K p i * K j p * K p k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hg.1 p hp i hi hpi) (hg.1 j hj p hp hpj.symm))
      (hg.1 p hp k hk hpk)
  apply mul_left_cancel₀ nz
  unfold tri wt at he
  linear_combination he

private theorem dist_of_nonreal (hK : Herm K) {p i j : ℤ}
    (hne : tri K p i j ≠ star (tri K p i j)) : p ≠ i ∧ p ≠ j ∧ i ≠ j := by
  rw [star_tri hK] at hne
  refine ⟨?_, ?_, ?_⟩
  · intro e
    subst i
    apply hne
    unfold tri
    ac_rfl
  · intro e
    subst j
    apply hne
    unfold tri
    ac_rfl
  · intro e
    subst j
    exact hne rfl

set_option maxHeartbeats 800000 in
theorem adjacent (hK : Herm K) (hL : Herm L) (h : PME K L) (hg : GenericOn K s)
    (p : ℤ) (hp : p ∈ s) (i : ℤ) (hi : i ∈ s)
    (j : ℤ) (hj : j ∈ s) (k : ℤ) (hk : k ∈ s) :
    (tri L p i j = tri K p i j ∧ tri L p i k = tri K p i k) ∨
    (tri L p i j = star (tri K p i j) ∧ tri L p i k = star (tri K p i k)) := by
  have cj := tri_choice hK hL h p i j
  have ck := tri_choice hK hL h p i k
  by_cases hjk : j = k
  · subst k
    exact cj.imp (fun e => ⟨e, e⟩) (fun e => ⟨e, e⟩)
  by_cases rj : tri K p i j = star (tri K p i j)
  · have e := cj.elim id (fun f => f.trans rj.symm)
    exact ck.imp (fun f => ⟨e, f⟩) (fun f => ⟨e.trans rj, f⟩)
  by_cases rk : tri K p i k = star (tri K p i k)
  · have e := ck.elim id (fun f => f.trans rk.symm)
    exact cj.imp (fun f => ⟨f, e⟩) (fun f => ⟨f, e.trans rk⟩)
  obtain ⟨hpi, hpj, hij⟩ := dist_of_nonreal hK rj
  obtain ⟨_, hpk, hik⟩ := dist_of_nonreal hK rk
  have nx := separated hK hg hp hi hj hk hpi hpj hpk hij hik hjk
  have ny := separated hK hg hp hj hk hi hpj hpk hpi hjk hij.symm hik.symm
  have sync := scalar_sync _ _ _ _ _ _ nx ny
    (face_choice hK hL h p i j k) (face_choice hK hL h p j k i)
    (face_choice hK hL h p k i j)
    (by
      rw [prod_face K, prod_face L, ← den_eq h]
      simp only [star_mul', star_pow, den_real hK]
      rw [← add_mul, ← add_mul, h.tris hK hL i j k])
    (by
      rw [sum_face K, sum_face L, ← den_eq h]
      simp only [star_mul', den_real hK]
      rw [← add_mul, ← add_mul, quad_eq hK hL h p i j k])
  have nz (a : ℤ) (ha : a ∈ s) (hne : p ≠ a) : wt K p a ≠ 0 :=
    mul_ne_zero (hg.1 p hp a ha hne) (hg.1 a ha p hp hne.symm)
  simp only [face, ← wt_eq h, star_mul', wt_real hK] at sync
  rcases sync with ⟨u, v⟩ | ⟨u, v⟩
  · have ev := congrArg star (mul_right_cancel₀ (nz j hj hpj) v)
    rw [star_tri hL, star_tri hK] at ev
    exact Or.inl ⟨mul_right_cancel₀ (nz k hk hpk) u, ev⟩
  · have ev := congrArg star (mul_right_cancel₀ (nz j hj hpj) v)
    rw [star_tri hL, star_tri hK p k i] at ev
    exact Or.inr ⟨mul_right_cancel₀ (nz k hk hpk) u, ev⟩

end Phase

/-- A single orientation suffices for all triangles, including repeated sites. -/
theorem phase {K L : Kernel} {s : Finset ℤ}
    (hK : Herm K) (hL : Herm L) (h : PME K L) (hg : GenericOn K s) :
    SameTriOn K L s ∨ SameTriOn (star K) L s :=
  phase_glue hK hL h.modulus hg (Phase.adjacent hK hL h hg)

end Dpp
