import Mathlib

/-! Principal minors and finite paths for Hermitian kernels on the integer lattice. -/

noncomputable section

namespace Dpp

open Filter Topology

abbrev Kernel := ℤ → ℤ → ℂ

def toe (a : ℤ → ℂ) : Kernel := fun i j => a (j - i)

def Herm (K : Kernel) : Prop := ∀ i j, K j i = star (K i j)

def SymmSeq (a : ℤ → ℂ) : Prop := ∀ n, a (-n) = star (a n)

def Decay (a : ℤ → ℂ) : Prop := Tendsto a atTop (𝓝 0)

/-- Repetitions are allowed here to simplify the update formula. -/
def PME (K L : Kernel) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℤ),
    (Matrix.of fun i j => K (x i) (x j)).det =
    (Matrix.of fun i j => L (x i) (x j)).det

/-- The data for every positive order and every injective tuple of sites. -/
def Minors (a b : ℤ → ℂ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x : Fin m → ℤ, Function.Injective x →
    (Matrix.of fun i j => a (x j - x i)).det =
    (Matrix.of fun i j => b (x j - x i)).det

def SameMod (K L : Kernel) : Prop := ∀ i j, K i j * K j i = L i j * L j i

def tri (K : Kernel) (i j k : ℤ) : ℂ := K i j * K j k * K k i

def update (K : Kernel) (z : ℤ) (t : ℝ) : Kernel :=
  fun x y => K x y - (t : ℂ) * K x z * K z y

def Conn (K : Kernel) : Prop :=
  ∀ s : Set ℤ, s.Nonempty → sᶜ.Nonempty → ∃ i ∈ s, ∃ j ∉ s, K i j ≠ 0

/-- All two-by-two minors across a nontrivial partition vanish. -/
def Cut (K : Kernel) (s : Set ℤ) : Prop :=
  s.Nontrivial ∧ sᶜ.Nontrivial ∧
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∉ s, ∀ l ∉ s, K i k * K j l = K i l * K j k

def NoCut (K : Kernel) : Prop := ∀ s : Set ℤ, ¬ Cut K s

def GenericOn (K : Kernel) (s : Finset ℤ) : Prop :=
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → K i j ≠ 0) ∧
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ l ∈ s,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    K i k * K j l ≠ K i l * K j k

def SameTriOn (K L : Kernel) (s : Finset ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, tri K i j k = tri L i j k

/-- The list specifies the intermediate sites. Repeated sites are allowed. -/
def path (K : Kernel) (i : ℤ) : List ℤ → ℤ → ℂ
  | [], j => K i j
  | k :: ks, j => K i k * path K k ks j

def SameCycles (K L : Kernel) : Prop :=
  ∀ i : ℤ, ∀ ks : List ℤ, path K i ks i = path L i ks i

/-- Multiplication by a character, with an optional global conjugation. -/
def Orbit (a b : ℤ → ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧
    ((∀ n : ℤ, b n = z ^ n * a n) ∨ (∀ n : ℤ, b n = z ^ n * star (a n)))

theorem SymmSeq.herm {a : ℤ → ℂ} (h : SymmSeq a) : Herm (toe a) := by
  intro i j
  simpa [toe] using h (j - i)
end Dpp
