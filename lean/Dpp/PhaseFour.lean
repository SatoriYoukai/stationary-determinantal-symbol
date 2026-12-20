import Dpp.Basic

noncomputable section

namespace Dpp

/-- One orientation of each of the three undirected four-cycles. -/
def quad (K : Kernel) (p i j k : ℤ) : ℂ :=
  K p i * K i j * K j k * K k p +
  K p j * K j k * K k i * K i p +
  K p k * K k i * K i j * K j p

private def minorAt (K : Kernel) {n : ℕ} (x : Fin n → ℤ) : ℂ :=
  (Matrix.of fun i j => K (x i) (x j)).det

private def det3Rows (K : Kernel) (a b c x y z : ℤ) : ℂ :=
  K a x * K b y * K c z - K a x * K b z * K c y -
  K a y * K b x * K c z + K a y * K b z * K c x +
  K a z * K b x * K c y - K a z * K b y * K c x

private theorem minorAt_one (K : Kernel) (a : ℤ) :
    minorAt K ![a] = K a a := by
  simp only [minorAt, Matrix.det_fin_one]
  rfl

private theorem minorAt_two (K : Kernel) (a b : ℤ) :
    minorAt K ![a,b] = K a a * K b b - K a b * K b a := by
  simp only [minorAt, Matrix.det_fin_two]
  rfl

private theorem minorAt_three (K : Kernel) (a b c : ℤ) :
    minorAt K ![a,b,c] = det3Rows K a b c a b c := by
  simp only [minorAt, Matrix.det_fin_three]
  rfl

private theorem minorAt_four (K : Kernel) (a b c d : ℤ) :
    minorAt K ![a,b,c,d] =
      (-1 : ℂ) ^ (0 : ℕ) * K a a * det3Rows K b c d b c d +
      (-1 : ℂ) ^ (1 : ℕ) * K a b * det3Rows K b c d a c d +
      (-1 : ℂ) ^ (2 : ℕ) * K a c * det3Rows K b c d a b d +
      (-1 : ℂ) ^ (3 : ℕ) * K a d * det3Rows K b c d a b c := by
  simp only [minorAt, Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four,
    Matrix.det_fin_three]
  rfl

/-- Negative fourth cumulant written as a polynomial in principal minors.
The indices label positions, so the identity also applies to repeated sites. -/
private def fourCycles (K : Kernel) (a b c d : ℤ) : ℂ :=
  -minorAt K ![a,b,c,d] +
  minorAt K ![a] * minorAt K ![b,c,d] + minorAt K ![b] * minorAt K ![a,c,d] +
  minorAt K ![c] * minorAt K ![a,b,d] + minorAt K ![d] * minorAt K ![a,b,c] +
  minorAt K ![a,b] * minorAt K ![c,d] + minorAt K ![a,c] * minorAt K ![b,d] +
  minorAt K ![a,d] * minorAt K ![b,c] -
  2 * (minorAt K ![a,b] * minorAt K ![c] * minorAt K ![d] +
       minorAt K ![a,c] * minorAt K ![b] * minorAt K ![d] +
       minorAt K ![a,d] * minorAt K ![b] * minorAt K ![c] +
       minorAt K ![b,c] * minorAt K ![a] * minorAt K ![d] +
       minorAt K ![b,d] * minorAt K ![a] * minorAt K ![c] +
       minorAt K ![c,d] * minorAt K ![a] * minorAt K ![b]) +
  6 * minorAt K ![a] * minorAt K ![b] * minorAt K ![c] * minorAt K ![d]

set_option maxHeartbeats 2000000 in
private theorem fourCycles_eq {K : Kernel} (hK : Herm K) (p i j k : ℤ) :
    fourCycles K p i j k = quad K p i j k + star (quad K p i j k) := by
  have hs (x y : ℤ) : star (K x y) = K y x := (hK x y).symm
  simp only [fourCycles, minorAt_four, minorAt_three, minorAt_two, minorAt_one,
    det3Rows, quad, star_add, star_mul, hs]
  ring

/-- Principal minor equality preserves the sum of all six oriented four-cycles. -/
theorem quad_eq {K L : Kernel} (hK : Herm K) (hL : Herm L) (h : PME K L)
    (p i j k : ℤ) :
    quad L p i j k + star (quad L p i j k) =
      quad K p i j k + star (quad K p i j k) := by
  have hm {n : ℕ} (x : Fin n → ℤ) : minorAt K x = minorAt L x := h (Fin n) x
  rw [← fourCycles_eq hK, ← fourCycles_eq hL]
  simp only [fourCycles, hm]

end Dpp
