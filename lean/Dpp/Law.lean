import Dpp.Basic

/-! Finite inclusion probabilities determine a law on binary configurations. -/

namespace Dpp

open MeasureTheory MeasurableSpace

/-- The inclusion formula for a law with Toeplitz kernel. Probability normalization
is a separate hypothesis of the identification theorem. -/
def IsLaw (μ : Measure (ℤ → Bool)) (a : ℤ → ℂ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x : Fin m → ℤ, Function.Injective x →
    (μ.real {η | ∀ i, η (x i) = true} : ℂ) =
      (Matrix.of fun i j => a (x j - x i)).det

private def ones (s : Finset ℤ) : Set (ℤ → Bool) :=
  ⋂ i ∈ s, (fun η : ℤ → Bool => η i) ⁻¹' {true}

private theorem ones_piSystem : IsPiSystem (Set.range ones) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext η
  simp only [ones, Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

private theorem ones_generate :
    (MeasurableSpace.pi : MeasurableSpace (ℤ → Bool)) = generateFrom (Set.range ones) := by
  apply le_antisymm
  · unfold MeasurableSpace.pi
    refine iSup_le fun i => measurable_iff_comap_le.mp (measurable_to_bool ?_)
    apply measurableSet_generateFrom
    exact ⟨{i}, by ext η; simp [ones]⟩
  · apply generateFrom_le
    rintro _ ⟨s, rfl⟩
    unfold ones
    exact s.measurableSet_biInter fun i _ =>
      (measurable_pi_apply (X := fun _ : ℤ => Bool) i) (measurableSet_singleton true)

private theorem ones_enum (s : Finset ℤ) :
    ones s = {η | ∀ i, η (s.orderEmbOfFin rfl i) = true} := by
  ext η
  simp only [ones, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  change (∀ j ∈ (↑s : Set ℤ), η j = true) ↔ _
  rw [← s.range_orderEmbOfFin rfl, Set.forall_mem_range]

/-- For probability laws satisfying the inclusion formula, equality of every
positive-order principal minor on distinct sites is equivalent to equality in law. -/
theorem law_eq_iff_minors {μ ν : Measure (ℤ → Bool)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℤ → ℂ}
    (hμ : IsLaw μ a) (hν : IsLaw ν b) : μ = ν ↔ Minors a b := by
  constructor
  · rintro rfl m hm x hx
    exact (hμ m hm x hx).symm.trans (hν m hm x hx)
  · intro h
    refine ext_of_generate_finite _ ones_generate ones_piSystem ?_ (by simp)
    rintro _ ⟨s, rfl⟩
    obtain rfl | hs := s.eq_empty_or_nonempty
    · have h0 : ones ∅ = Set.univ := by ext η; simp [ones]
      simp [h0]
    have hm := Finset.card_pos.mpr hs
    let x := s.orderEmbOfFin rfl
    have he := (hμ s.card hm x x.injective).trans
      ((h s.card hm x x.injective).trans (hν s.card hm x x.injective).symm)
    rw [ones_enum]
    exact (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top ν _)).mp
      (Complex.ofReal_injective he)

end Dpp
