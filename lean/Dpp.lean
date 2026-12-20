import Dpp.Rigidity
import Dpp.Geometric
import Dpp.Cut
import Dpp.Character
import Dpp.Reduction
import Dpp.FourierConverse
import Dpp.Law

/-! Lyons–Steif Question 9.7 on the integer lattice. -/

namespace Dpp

open MeasureTheory AddCircle

/-- For connected supports a cut-free kernel controls both orientations.
If both kernels have cuts, compare the resulting geometric sequences. -/
theorem connected_orbit {a b : ℤ → ℂ}
    (ha : SymmSeq a) (hb : SymmSeq b) (da : Decay a) (db : Decay b)
    (hp : PME (toe a) (toe b)) (ca : Conn (toe a)) (cb : Conn (toe b)) :
    Orbit a b := by
  by_cases na : NoCut (toe a)
  · exact cycle_orbit ha hb ca hp.modulus (noCut_cycles ha.herm hb.herm hp ca na)
  by_cases nb : NoCut (toe b)
  · have hp' : PME (toe b) (toe a) := fun ι _ _ x => (hp ι x).symm
    apply cycle_orbit ha hb ca hp.modulus
    exact (noCut_cycles hb.herm ha.herm hp' cb nb).imp SameCycles.reverse SameCycles.flip
  exact geometric_orbit ha hb hp (geometric ha da ca na) (geometric hb db cb nb)

/-- All Hermitian sequences on the integers tending to zero at positive infinity,
with equal principal minors of every positive order on distinct integer sites. -/
theorem toeplitz_identification {a b : ℤ → ℂ}
    (ha : SymmSeq a) (hb : SymmSeq b) (da : Decay a) (db : Decay b)
    (h : Minors a b) : Orbit a b :=
  reduce_to_conn connected_orbit ha hb da db h.pme

/-- The finite-minor formulation of Question 9.7. -/
theorem symbol_identification {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : AEMeasurable f haarAddCircle) (hg : AEMeasurable g haarAddCircle)
    (bf : ∀ᵐ t ∂haarAddCircle, f t ∈ Set.Icc (0 : ℝ) 1)
    (bg : ∀ᵐ t ∂haarAddCircle, g t ∈ Set.Icc (0 : ℝ) 1) :
    Minors (fourierCoeff (fun t => (f t : ℂ))) (fourierCoeff (fun t => (g t : ℂ))) ↔
    ∃ a : AddCircle (1 : ℝ), (∀ᵐ t ∂haarAddCircle, g t = f (a + t)) ∨
      (∀ᵐ t ∂haarAddCircle, g t = f (a - t)) :=
  ⟨lyons_steif toeplitz_identification hf hg bf bg, lyons_steif_converse⟩

/-- Equality of the two probability laws, specified only through their
finite all-ones cylinder probabilities, characterizes the symbol orbit. -/
theorem process_identification {f g : AddCircle (1 : ℝ) → ℝ}
    {μ ν : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : AEMeasurable f haarAddCircle) (hg : AEMeasurable g haarAddCircle)
    (bf : ∀ᵐ t ∂haarAddCircle, f t ∈ Set.Icc (0 : ℝ) 1)
    (bg : ∀ᵐ t ∂haarAddCircle, g t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : IsLaw μ (fourierCoeff (fun t => (f t : ℂ))))
    (hν : IsLaw ν (fourierCoeff (fun t => (g t : ℂ)))) :
    μ = ν ↔ ∃ a : AddCircle (1 : ℝ), (∀ᵐ t ∂haarAddCircle, g t = f (a + t)) ∨
      (∀ᵐ t ∂haarAddCircle, g t = f (a - t)) :=
  (law_eq_iff_minors hμ hν).trans (symbol_identification hf hg bf bg)

end Dpp
