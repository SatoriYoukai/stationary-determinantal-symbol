import Dpp.Basic

namespace Dpp

/-! Adjacent triangle comparisons determine a common choice on a complete support.
Only the nonvanishing part of genericity is used in this step. -/

private theorem glue_rotate {A B : Kernel} {i j k : ℤ}
    (h : tri A i j k = tri B i j k) : tri A j k i = tri B j k i := by
  calc
    tri A j k i = tri A i j k := by unfold tri; ac_rfl
    _ = tri B i j k := h
    _ = tri B j k i := by unfold tri; ac_rfl

private theorem glue_flip {A B : Kernel} (ha : Herm A) (hb : Herm B) {i j k : ℤ}
    (h : tri A i j k = tri B i j k) : tri A j i k = tri B j i k := by
  have rev : ∀ M : Kernel, Herm M → tri M j i k = star (tri M i j k) := by
    intro M hm
    unfold tri
    rw [star_mul, star_mul, ← hm i j, ← hm j k, ← hm k i]
    ac_rfl
  rw [rev A ha, rev B hb, h]

private theorem glue_identity (M : Kernel) (p i j k : ℤ) :
    tri M p i j * tri M p j k * tri M p k i =
      tri M i j k * ((M p i * M i p) * (M p j * M j p) * (M p k * M k p)) := by
  unfold tri
  ac_rfl

/-- Recover a face from the other three faces. When the apex is repeated,
one of the given faces already gives the answer, even if the diagonal vanishes. -/
private theorem glue_face {A B : Kernel} {s : Finset ℤ} (hm : SameMod A B)
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j ≠ 0)
    {p i j k : ℤ} (hp : p ∈ s) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (u : tri A p i j = tri B p i j) (v : tri A p j k = tri B p j k)
    (w : tri A p k i = tri B p k i) : tri A i j k = tri B i j k := by
  by_cases hpi : p = i
  · subst p
    exact v
  by_cases hpj : p = j
  · subst p
    exact glue_rotate (glue_rotate w)
  by_cases hpk : p = k
  · subst p
    exact glue_rotate u
  have nz : ∀ x ∈ s, p ≠ x → A p x * A x p ≠ 0 := fun x hx h =>
    mul_ne_zero (hn p hp x hx h) (hn x hx p hp h.symm)
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz i hi hpi) (nz j hj hpj)) (nz k hk hpk))
  rw [← glue_identity A p i j k, u, v, w, glue_identity B p i j k,
    hm p i, hm p j, hm p k]

/-- A disagreement on i,j,k persists on p,j,k if both faces meeting the
edge i,p agree. This formulation lets us switch between two candidate kernels. -/
private theorem glue_move {A B : Kernel} {s : Finset ℤ}
    (ha : Herm A) (hb : Herm B) (hm : SameMod A B)
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j ≠ 0)
    {p i j k : ℤ} (hp : p ∈ s) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (bad : tri A i j k ≠ tri B i j k)
    (u : tri A i p j = tri B i p j) (v : tri A i p k = tri B i p k) :
    tri A p j k ≠ tri B p j k :=
  fun h => bad (glue_face hm hn hp hi hj hk (glue_flip ha hb u) h (glue_rotate v))

private theorem glue_star (K : Kernel) (p i j : ℤ) :
    tri (star K) p i j = star (tri K p i j) := by
  change star (K p i) * star (K i j) * star (K j p) = star (K p i * K i j * K j p)
  rw [star_mul', star_mul']

/-- If each pair of triangles sharing an edge has a simultaneous choice
of orientation, then the entire finite set has one such choice. -/
theorem phase_glue {K L : Kernel} {s : Finset ℤ} (hK : Herm K) (hL : Herm L)
    (hm : SameMod K L) (hg : GenericOn K s)
    (hlocal : ∀ p ∈ s, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      (tri L p i j = tri K p i j ∧ tri L p i k = tri K p i k) ∨
      (tri L p i j = star (tri K p i j) ∧ tri L p i k = star (tri K p i k))) :
    SameTriOn K L s ∨ SameTriOn (star K) L s := by
  by_cases hall : SameTriOn (star K) L s
  · exact Or.inr hall
  left
  unfold SameTriOn at hall
  push Not at hall
  obtain ⟨p, hp, i, hi, j, hj, badStar⟩ := hall
  have hs : Herm (star K) := by
    intro x y
    change star (K y x) = star (star (K x y))
    rw [hK x y]
  have sm : SameMod (star K) L := by
    intro x y
    change star (K x y) * star (K y x) = L x y * L y x
    rw [← hK x y, ← hK y x, mul_comm (K y x), hm x y]
  have sn : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (star K) x y ≠ 0 := by
    intro x hx y hy hxy
    exact star_ne_zero.mpr (hg.1 x hx y hy hxy)
  -- The fixed triangle forces agreement along p,i.
  have row : ∀ x ∈ s, tri K p i x = tri L p i x := by
    intro x hx
    rcases hlocal p hp i hi j hj x hx with h | h
    · exact h.2.symm
    · exact (badStar ((glue_star K p i j).trans h.1.symm)).elim
  have anchored : ∀ k ∈ s, ∀ l ∈ s, tri K p k l = tri L p k l := by
    intro k hk l hl
    by_contra bad
    have other : ∀ x ∈ s, tri (star K) p k x = tri L p k x := by
      intro x hx
      rcases hlocal p hp k hk l hl x hx with h | h
      · exact (bad h.1.symm).elim
      · exact (glue_star K p k x).trans h.2.symm
    -- Opposite forced choices would persist at the common edge i,k.
    rcases hlocal i hi k hk j hj l hl with h | h
    · exact glue_move hK hL hm hg.1 hi hp hk hl bad (row k hk) (row l hl) h.2.symm
    · exact glue_move hs hL sm sn hk hp hi hj badStar (other i hi) (other j hj)
        (glue_flip hs hL ((glue_star K i k j).trans h.1.symm))
  intro a ha b hb c hc
  exact glue_face hm hg.1 hp ha hb hc (anchored a ha b hb) (anchored b hb c hc)
    (anchored c hc a ha)

end Dpp
