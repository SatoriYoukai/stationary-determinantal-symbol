import Dpp.PME

noncomputable section
open Matrix


namespace Dpp

/-- Expand the first row of the bordered matrix before taking its Schur complement.
The lower-right block may be singular, and the new index may repeat an old one. -/
private theorem det_border {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (a t : ℂ) (r c : ι → ℂ) :
    (Matrix.of fun i j => D i j - t * c i * r j).det =
      t * (fromBlocks (Matrix.of fun (_ _ : Unit) => a)
        (Matrix.of fun (_ : Unit) j => r j) (Matrix.of fun i (_ : Unit) => c i) D).det +
      (1 - t * a) * D.det := by
  let B : Matrix Unit ι ℂ := Matrix.of fun _ j => r j
  let C : Matrix ι Unit ℂ := Matrix.of fun i _ => c i
  let M := fromBlocks (Matrix.of fun (_ _ : Unit) => a) B C D
  let E := fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit ι ℂ) C D
  let k : Unit ⊕ ι := Sum.inl ()
  have hE : M.updateRow k (E k) = E := by
    apply Matrix.ext
    rintro (⟨⟩ | i) (⟨⟩ | j) <;> simp [M, E, k, updateRow_apply]
  have hM : fromBlocks 1 (t • B) C D =
      M.updateRow k (t • M k + (1 - t * a) • E k) := by
    apply Matrix.ext
    rintro (⟨⟩ | i) (⟨⟩ | j) <;>
      simp [M, E, k, updateRow_apply, smul_eq_mul]
  have hD : (Matrix.of fun i j => D i j - t * c i * r j) = D - C * (t • B) := by
    apply Matrix.ext
    intro i j
    simp only [of_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.smul_apply, C, B, smul_eq_mul]
    ring
  have hdE : E.det = D.det := by
    unfold E
    rw [det_fromBlocks_zero₁₂, det_one, one_mul]
  change _ = t * M.det + (1 - t * a) * D.det
  rw [hD, ← det_fromBlocks_one₁₁, hM, det_updateRow_add, det_updateRow_smul,
    det_updateRow_smul, updateRow_eq_self, hE, hdE]

private theorem det_update {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Kernel) (x : ι → ℤ) (z : ℤ) (t : ℝ) :
    (Matrix.of fun i j => Dpp.update K z t (x i) (x j)).det =
      (t : ℂ) * (Matrix.of fun i j : Unit ⊕ ι =>
        K (Sum.elim (fun _ => z) x i) (Sum.elim (fun _ => z) x j)).det +
      (1 - (t : ℂ) * K z z) * (Matrix.of fun i j => K (x i) (x j)).det := by
  have he : (Matrix.of fun i j : Unit ⊕ ι =>
        K (Sum.elim (fun _ => z) x i) (Sum.elim (fun _ => z) x j)) =
      fromBlocks (Matrix.of fun (_ _ : Unit) => K z z)
        (Matrix.of fun (_ : Unit) j => K z (x j))
        (Matrix.of fun i (_ : Unit) => K (x i) z)
        (Matrix.of fun i j => K (x i) (x j)) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  rw [he]
  exact det_border (Matrix.of fun i j => K (x i) (x j)) (K z z) (t : ℂ)
    (fun j => K z (x j)) (fun i => K (x i) z)

variable {K L : Kernel}

theorem PME.update (h : PME K L) (z : ℤ) (t : ℝ) :
    PME (Dpp.update K z t) (Dpp.update L z t) := by
  intro ι _ _ x
  rw [det_update, det_update, h (Unit ⊕ ι) (Sum.elim (fun _ => z) x), h.diag z, h ι x]

theorem Herm.update (h : Herm K) (z : ℤ) (t : ℝ) : Herm (Dpp.update K z t) := by
  intro x y
  have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  simp only [Dpp.update, star_sub, star_mul, ht, ← h x y, ← h x z, ← h z y]
  ring

end Dpp
