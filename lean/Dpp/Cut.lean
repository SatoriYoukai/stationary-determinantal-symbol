import Dpp.Basic
import Dpp.CutPeak
import Dpp.CutFar
import Dpp.CutTails

/-!
A cut of a connected Hermitian Toeplitz kernel with decaying coefficients
is a half-line cut. The two boundary rows then give the geometric recurrence.
-/

namespace Dpp

variable {a : ℤ → ℂ} {s : Set ℤ}

private theorem cutFlip (ha : SymmSeq a) (cs : Cut (toe a) s) :
    Cut (toe a) sᶜ := by
  refine ⟨cs.2.1, by simpa only [compl_compl] using cs.1, ?_⟩
  intro i hi j hj k hk l hl
  have hk' : k ∈ s := by simpa only [Set.mem_compl_iff, not_not] using hk
  have hl' : l ∈ s := by simpa only [Set.mem_compl_iff, not_not] using hl
  have e := congrArg (star : ℂ → ℂ) (cs.2.2 k hk' l hl' i hi j hj)
  rw [star_mul, star_mul, ← ha.herm k i, ← ha.herm l j,
      ← ha.herm k j, ← ha.herm l i] at e
  rw [mul_comm (toe a i k), e]

private theorem cutNorm (cs : Cut (toe a) s) (x y u v : ℤ)
    (hx : x ∈ s) (hy : y ∈ s) (hu : u ∉ s) (hv : v ∉ s) :
    ‖a (u - x)‖ * ‖a (v - y)‖ = ‖a (v - x)‖ * ‖a (u - y)‖ := by
  simpa only [toe, norm_mul] using
    congrArg (fun z : ℂ => ‖z‖) (cs.2.2 x hx y hy u hu v hv)

private theorem geometricOfBoundary (cs : Cut (toe a) s) (h1 : a 1 ≠ 0)
    (p : ℤ) (hp : p ∈ s) (hp' : p - 1 ∈ s) (hgt : ∀ v : ℤ, p < v → v ∉ s) :
    ∃ r : ℂ, ∀ n : ℕ, a ((n : ℤ) + 1) = a 1 * r ^ n := by
  refine ⟨a 2 / a 1, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e := cs.2.2 p hp (p - 1) hp' (p + 1) (hgt _ (by omega))
      (p + (n : ℤ) + 1) (hgt _ (by omega))
    unfold toe at e
    rw [show p + 1 - p = 1 by omega,
        show p + (n : ℤ) + 1 - (p - 1) = (n : ℤ) + 1 + 1 by omega,
        show p + (n : ℤ) + 1 - p = (n : ℤ) + 1 by omega,
        show p + 1 - (p - 1) = 2 by omega] at e
    rw [Nat.cast_succ]
    calc
      a ((n : ℤ) + 1 + 1) = a ((n : ℤ) + 1) * a 2 / a 1 :=
        (eq_div_iff h1).2 (by rw [mul_comm]; exact e)
      _ = _ := by rw [mul_div_assoc, ih, pow_succ, mul_assoc]

/-- Orient the cut so that its first side is bounded above. A peak edge from
any other point of this side would give a longer peak edge upon crossing
with the outward edge from its maximum. -/
private theorem geometricOfBoundedCut (ha : SymmSeq a) (cs : Cut (toe a) s)
    (htop : BddAbove s) (hbot : BddBelow s ∨ BddBelow sᶜ)
    {h : ℤ} (hh : 0 < h) (hpos : 0 < ‖a h‖)
    (hmax : ∀ d : ℤ, d ≠ 0 → ‖a d‖ ≤ ‖a h‖)
    (hlong : ∀ d : ℤ, h < d → ‖a d‖ < ‖a h‖) :
    a 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, a ((n : ℤ) + 1) = a 1 * r ^ n := by
  obtain ⟨b, hb⟩ := htop
  obtain ⟨p, hp, hpmax⟩ := Int.exists_greatest_of_bdd (P := fun x => x ∈ s)
    ⟨b, fun _ hx => hb hx⟩ cs.1.nonempty
  have hgt (v : ℤ) (hv : p < v) : v ∉ s := fun hm => (not_le_of_gt hv) (hpmax v hm)
  have peak (x u : ℤ) (hx : x ∈ s) (hu : u ∉ s)
      (he : ‖a (u - x)‖ = ‖a h‖) : p ≤ x := by
    by_contra! hxp
    have hne : u - p ≠ 0 := by
      intro heq
      exact hu (by rw [sub_eq_zero.mp heq]; exact hp)
    have e := cutNorm cs x p u (p + h) hx hp hu (hgt _ (by omega))
    rw [he, show p + h - p = h by omega] at e
    have hlt : ‖a (p + h - x)‖ * ‖a (u - p)‖ < ‖a h‖ * ‖a h‖ :=
      (mul_le_mul_of_nonneg_left (hmax _ hne) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (hlong _ (by omega)) hpos)
    exact (ne_of_lt hlt) e.symm
  rcases hbot with ⟨c, hc⟩ | ⟨c, hc⟩
  · -- A bounded side would have two distinct outward peak edges.
    obtain ⟨q, hq, hqmin⟩ := Int.exists_least_of_bdd (P := fun x => x ∈ s)
      ⟨c, fun _ hx => hc hx⟩ cs.1.nonempty
    have hout : q - h ∉ s := by
      intro hm
      have := hqmin _ hm
      omega
    have hpq := peak q (q - h) hq hout (by
      rw [show q - h - q = -h by omega, ha h, norm_star])
    obtain ⟨x, hx, hxne⟩ := cs.1.exists_ne p
    have := hqmin x hx
    have := hpmax x hx
    omega
  · -- Compare p → p+h with q-h → q, where q is the first point outside.
    obtain ⟨q, hq, hqmin⟩ := Int.exists_least_of_bdd (P := fun x => x ∈ sᶜ)
      ⟨c, fun _ hx => hc hx⟩ cs.2.1.nonempty
    have hleft (x : ℤ) (hx : x < q) : x ∈ s := by
      by_contra hm
      exact (not_le_of_gt hx) (hqmin x hm)
    have hpq := peak (q - h) q (hleft _ (by omega)) hq (by
      rw [show q - (q - h) = h by omega])
    have hqp := hqmin (p + 1) (hgt _ (by omega))
    have hone : h = 1 := by omega
    have h1 : a 1 ≠ 0 := by
      rw [← hone]
      exact norm_pos_iff.mp hpos
    exact ⟨h1, geometricOfBoundary cs h1 p hp (hleft _ (by omega)) hgt⟩

/-- A nontrivial cut forces all positive coefficients to be geometric,
including the possible ratio zero. -/
theorem geometric (ha : SymmSeq a) (hd : Decay a) (hc : Conn (toe a))
    (hn : ¬ NoCut (toe a)) :
    a 1 ≠ 0 ∧ ∃ r : ℂ, ∀ n : ℕ, a ((n : ℤ) + 1) = a 1 * r ^ n := by
  obtain ⟨s, cs⟩ : ∃ s : Set ℤ, Cut (toe a) s := by
    by_contra h
    exact hn (fun s c => h ⟨s, c⟩)
  have hs (d : ℤ) : ‖a (-d)‖ = ‖a d‖ := by rw [ha d, norm_star]
  obtain ⟨i, hi, j, hj, hij⟩ := hc s cs.1.nonempty cs.2.1.nonempty
  have hne : j - i ≠ 0 := by
    intro he
    exact hj (by rw [sub_eq_zero.mp he]; exact hi)
  obtain ⟨h, hh, hpos, hmax, hlong⟩ := cutPeak hs hd ⟨j - i, hne, hij⟩
  have far := cutFar hs hd (cutNorm cs) ⟨‖a h‖, hpos, hmax⟩
  obtain ⟨htop, hbot⟩ := cutTails (a := a) (s := s) hc far
  rcases htop with ht | ht
  · exact geometricOfBoundedCut ha cs ht hbot hh hpos hmax hlong
  · exact geometricOfBoundedCut ha (cutFlip ha cs) ht
      (by simpa only [compl_compl] using hbot.symm) hh hpos hmax hlong

end Dpp
