import Dpp.Basic

namespace Dpp

variable {K L : Kernel}

/-- Repeated indices give a repeated row. For injective lists one may use any
finite indexing type by simultaneous reindexing of rows and columns. -/
theorem Minors.pme {a b : ℤ → ℂ} (h : Minors a b) : PME (toe a) (toe b) := by
  intro ι _ _ x
  by_cases hx : Function.Injective x
  · cases isEmpty_or_nonempty ι with
    | inl he =>
      let := he
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
    | inr hn =>
      let := hn
      let e := (Fintype.equivFin ι).symm
      rw [← Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => toe a (x i) (x j)),
        ← Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => toe b (x i) (x j))]
      exact h _ Fintype.card_pos (x ∘ e) (hx.comp e.injective)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hx
    have hz (T : Kernel) : (Matrix.of fun p q => T (x p) (x q)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext q
      simp only [Matrix.of_apply, hij]
    rw [hz, hz]

theorem PME.diag (h : PME K L) (i : ℤ) : K i i = L i i := by
  simpa only [Matrix.det_fin_one, Matrix.of_apply] using h (Fin 1) (fun _ => i)

theorem PME.modulus (h : PME K L) : SameMod K L := by
  intro i j
  have he := h (Fin 2) ![i, j]
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at he
  change K i i * K j j - K i j * K j i = L i i * L j j - L i j * L j i at he
  rw [h.diag i, h.diag j] at he
  exact sub_right_inj.mp he

private theorem det_three (hK : Herm K) (i j k : ℤ) :
    (Matrix.of fun p q => K (![i, j, k] p) (![i, j, k] q)).det =
      K i i * K j j * K k k - K i i * (K j k * K k j) -
      K j j * (K i k * K k i) - K k k * (K i j * K j i) +
      (tri K i j k + star (tri K i j k)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, show ![i, j, k] (0 : Fin 3) = i from rfl,
    show ![i, j, k] (1 : Fin 3) = j from rfl, show ![i, j, k] (2 : Fin 3) = k from rfl,
    tri, star_mul, ← hK i j, ← hK j k, ← hK k i]
  ring

theorem PME.tris (h : PME K L) (hK : Herm K) (hL : Herm L) (i j k : ℤ) :
    tri K i j k + star (tri K i j k) = tri L i j k + star (tri L i j k) := by
  have he := h (Fin 3) ![i, j, k]
  rw [det_three hK i j k, det_three hL i j k, h.diag i, h.diag j, h.diag k,
    h.modulus j k, h.modulus i k, h.modulus i j] at he
  exact add_left_cancel he

end Dpp
