import Dpp.DenseCut
import Dpp.DensePivot

/-!
A condition is stable if it survives sufficiently small updates at each fixed site.
The same path argument works for kernel entries and unnormalized pivot minors.
-/

noncomputable section
namespace Dpp
open Filter Topology

namespace DenseSupport

def Stable (P : Kernel → Kernel → Prop) : Prop :=
  ∀ A C z, P A C → ∀ᶠ t : ℝ in 𝓝 0, P (update A z t) (update C z t)

theorem stable_and {P Q : Kernel → Kernel → Prop} (hp : Stable P) (hq : Stable Q) :
    Stable (fun A C => P A C ∧ Q A C) := by
  intro A C z h
  exact (hp A C z h.1).and (hq A C z h.2)

theorem stable_base : Stable (fun A _ => Conn A ∧ NoCut A) := by
  intro A _ z h
  have hc : ContinuousAt (fun t : ℝ => 1 - (t : ℂ) * A z z) 0 := by fun_prop
  have hδ : ∀ᶠ t : ℝ in 𝓝 0, 1 - (t : ℂ) * A z z ≠ 0 :=
    hc.eventually_ne (by simp)
  exact hδ.mono fun _ ht => ⟨h.1.update ht, h.2.update ht⟩

theorem stable_nz (f : Kernel → ℂ)
    (hc : ∀ A z, ContinuousAt (fun t : ℝ => f (update A z t)) 0) :
    Stable (fun A _ => f A ≠ 0) := by
  intro A _ z h
  have hzero : update A z 0 = A := by
    funext x y
    simp [update]
  apply (hc A z).eventually_ne
  rwa [hzero]

theorem stable_entry (i j : ℤ) : Stable (fun A _ => A i j ≠ 0) := by
  apply stable_nz (fun A => A i j)
  intro A z
  simp only [update]
  fun_prop

theorem stable_minor (i k x y : ℤ) :
    Stable (fun A _ => pivotDet A i k x y ≠ 0) := by
  apply stable_nz (fun A => pivotDet A i k x y)
  intro A z
  simp only [pivotDet, update]
  fun_prop

theorem entry_path {K : Kernel} (hc : Conn K) {x y : ℤ} (hxy : x ≠ y) :
    Relation.TransGen (fun a b => K a b ≠ 0) x y := by
  let r : ℤ → ℤ → Prop := fun a b => K a b ≠ 0
  let s : Set ℤ := {a | Relation.ReflTransGen r x a}
  have hy : Relation.ReflTransGen r x y := by
    by_contra h
    obtain ⟨a, ha, b, hb, hab⟩ :=
      hc s ⟨x, Relation.ReflTransGen.refl⟩ ⟨y, h⟩
    exact hb (Relation.ReflTransGen.tail (r := r) ha hab)
  exact (Relation.reflTransGen_iff_eq_or_transGen.mp hy).resolve_left hxy.symm

/-- Retain the last edge while shortening the prefix of a directed path. -/
theorem fill_path (F : Kernel → Kernel)
    (hf : ∀ a b, Stable (fun A _ => F A a b ≠ 0))
    (hs : ∀ (A : Kernel) (a z b : ℤ) (t : ℝ), t ≠ 0 →
      F A a z ≠ 0 → F A z b ≠ 0 → F A a b = 0 → F (update A z t) a b ≠ 0)
    (K B : Kernel) {x y : ℤ} (h : Relation.TransGen (fun a b => F K a b ≠ 0) x y) :
    ∀ P, Stable P → P K B → ∃ A C, P A C ∧ F A x y ≠ 0 := by
  induction h with
  | single he =>
    intro P _ hp
    exact ⟨K, B, hp, he⟩
  | @tail z y _ hzy ih =>
    intro P hP hp
    obtain ⟨A, C, ⟨hAC, hzy'⟩, hxz⟩ :=
      ih _ (stable_and hP (hf z y)) ⟨hp, hzy⟩
    by_cases he : F A x y = 0
    · have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hpair⟩ :=
        (hpos.and ((hP A C z hAC).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨update A z t, update C z t, hpair, hs A x z y t ht.ne' hxz hzy' he⟩
    · exact ⟨A, C, hAC, he⟩

/-- A target can be imposed while retaining any given stable condition. -/
structure Target (Q : Kernel → Prop) : Prop where
  stable : Stable (fun A _ => Q A)
  reach : ∀ K B : Kernel, Conn K → NoCut K →
    ∀ P, Stable P → P K B → ∃ A C, P A C ∧ Q A

theorem target_true : Target (fun _ => True) := by
  constructor
  · intro _ _ _ _
    exact Eventually.of_forall fun _ => trivial
  · intro K B _ _ _ _ h
    exact ⟨K, B, h, trivial⟩

theorem target_and {Q R : Kernel → Prop} (hq : Target Q) (hr : Target R) :
    Target (fun A => Q A ∧ R A) := by
  refine ⟨stable_and hq.stable hr.stable, ?_⟩
  intro K B hc hn P hP hp
  obtain ⟨A, C, ⟨hAC, hc', hn'⟩, hq'⟩ :=
    hq.reach K B hc hn _ (stable_and hP stable_base) ⟨hp, hc, hn⟩
  obtain ⟨U, V, ⟨hUV, hq''⟩, hr'⟩ :=
    hr.reach A C hc' hn' _ (stable_and hP hq.stable) ⟨hAC, hq'⟩
  exact ⟨U, V, hUV, hq'', hr'⟩

theorem target_imp {p : Prop} {Q : Kernel → Prop} (h : p → Target Q) :
    Target (fun A => p → Q A) := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simpa [hp] using target_true

theorem target_all (s : Finset ℤ) {Q : ℤ → Kernel → Prop} (h : ∀ i, Target (Q i)) :
    Target (fun A => ∀ i ∈ s, Q i A) := by
  induction s using Finset.induction_on with
  | empty => simpa using target_true
  | @insert i s _ ih =>
    simpa only [Finset.forall_mem_insert] using target_and (h i) ih

theorem target_entry {x y : ℤ} (hxy : x ≠ y) : Target (fun A => A x y ≠ 0) := by
  refine ⟨stable_entry x y, ?_⟩
  intro K B hc _
  refine fill_path (fun A => A) stable_entry ?_ K B (entry_path hc hxy)
  intro A a z b t ht haz hzb hab
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  change A a b - (t : ℂ) * A a z * A z b ≠ 0
  rw [hab, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht' haz) hzb)

theorem target_minor {i j k l : ℤ} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Target (fun A => A i k * A j l ≠ A i l * A j k) := by
  have e : (fun A : Kernel => A i k * A j l ≠ A i l * A j k) =
      (fun A : Kernel => pivotDet A i k j l ≠ 0) := by
    funext A
    simp only [pivotDet, sub_ne_zero, mul_comm (A j k) (A i l)]
  rw [e]
  refine ⟨stable_minor i k j l, ?_⟩
  intro K B hc hn P hP hp
  obtain ⟨A, C, ⟨hAC, _, hn'⟩, hpiv⟩ :=
    (target_entry hik).reach K B hc hn _ (stable_and hP stable_base) ⟨hp, hc, hn⟩
  have hpath := pivotTransGen_of_noCut hn' hpiv hik hij.symm hjk hil.symm hkl.symm hjl
  refine fill_path (fun U => pivotDet U i k) (stable_minor i k) ?_ A C hpath P hP hAC
  intro U a z b t ht haz hzb hab
  exact pivotDet_update_ne_zero ht haz hzb hab

theorem target_generic (s : Finset ℤ) : Target (fun A => GenericOn A s) := by
  unfold GenericOn
  apply target_and
  · apply target_all s
    intro i
    apply target_all s
    intro j
    apply target_imp
    exact target_entry
  · apply target_all s
    intro i
    apply target_all s
    intro j
    apply target_all s
    intro k
    apply target_all s
    intro l
    apply target_imp
    intro hij
    apply target_imp
    intro hik
    apply target_imp
    intro hil
    apply target_imp
    intro hjk
    apply target_imp
    intro hjl
    apply target_imp
    exact target_minor hij hik hil hjk hjl

end DenseSupport

/-- Impose both nonzero entries and nonzero disjoint minors on a finite set,
retaining a property open along simultaneous real rank-one updates. -/
theorem dense_on (K B : Kernel) (hc : Conn K) (hn : NoCut K) (s : Finset ℤ)
    (P : Kernel → Kernel → Prop)
    (ho : ∀ A C z, P A C → ∀ᶠ t : ℝ in 𝓝 0, P (update A z t) (update C z t))
    (hp : P K B) : ∃ A C, P A C ∧ GenericOn A s :=
  (DenseSupport.target_generic s).reach K B hc hn P ho hp

end Dpp
