import Dpp.Basic

noncomputable section

namespace Dpp

variable {K L : Kernel} {s : Finset ℤ}

/-- Triangulate at the initial vertex. If the fan returns to the initial
vertex early, remove the resulting two-edge loop without dividing by a diagonal. -/
theorem SameTriOn.loop (ht : SameTriOn K L s)
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → K i j ≠ 0)
    (hd : ∀ i, K i i = L i i) (hm : SameMod K L)
    (i : ℤ) (hi : i ∈ s) (ks : List ℤ) (hk : ∀ k ∈ ks, k ∈ s) :
    path K i ks i = path L i ks i := by
  match ks with
  | [] => exact hd i
  | [j] => exact hm i j
  | j :: k :: ts =>
    have hj := hk j (by simp)
    have hk' := hk k (by simp)
    have ht' : ∀ v ∈ ts, v ∈ s := fun v hv => hk v (by simp [hv])
    by_cases e : i = k
    · subst k
      simp only [path, ← mul_assoc, hm i j, ht.loop hn hd hm i hi ts ht']
    · have he := ht.loop hn hd hm i hi (k :: ts)
        (fun v hv => hk v (List.mem_cons_of_mem j hv))
      apply mul_left_cancel₀ (mul_ne_zero (hn i hi k hk' e) (hn k hk' i hi (Ne.symm e)))
      calc
        _ = tri K i j k * path K i (k :: ts) i := by simp only [tri, path]; ring
        _ = tri L i j k * path L i (k :: ts) i := by rw [he, ht i hi j hj k hk']
        _ = _ := by rw [hm i k]; simp only [tri, path]; ring
termination_by ks.length

theorem path_continuous (i : ℤ) (ks : List ℤ) (j : ℤ) :
    Continuous (fun K : Kernel => path K i ks j) := by
  induction ks generalizing i with
  | nil => simp only [path]; fun_prop
  | cons k ts ih =>
    simp only [path]
    exact Continuous.mul (by fun_prop) (ih k)

theorem update_continuous (K : Kernel) (z : ℤ) :
    Continuous (update K z) := by
  unfold update
  fun_prop

@[simp] theorem update_zero (K : Kernel) (z : ℤ) : update K z 0 = K := by
  funext i j
  simp [update]

theorem path_star (K : Kernel) (i : ℤ) (ks : List ℤ) (j : ℤ) :
    path (star K) i ks j = star (path K i ks j) := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ts ih =>
    simp only [path, ih, star_mul, Pi.star_apply, mul_comm]

theorem SameCycles.reverse (h : SameCycles K L) : SameCycles L K :=
  fun i ks => (h i ks).symm

theorem SameCycles.flip (h : SameCycles (star K) L) : SameCycles (star L) K := by
  intro i ks
  rw [path_star, ← h, path_star, star_star]

theorem Herm.star_eq (h : Herm K) (i j : ℤ) : (star K) i j = K j i := (h i j).symm

theorem SameMod.conj_left (h : SameMod K L) (hK : Herm K) : SameMod (star K) L := by
  intro i j
  rw [hK.star_eq, hK.star_eq, mul_comm, h i j]

end Dpp
