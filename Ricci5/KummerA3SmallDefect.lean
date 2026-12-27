import Ricci5.KummerA3Density
import Mathlib.Analysis.Normed.Group.Tannery

/-! # A sufficient compact-core and escaping-shell criterion for the mode defect -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {I : ℕ → Type*} {σ K : ℝ}

/-- The indices may include the axial centre, time, chart and mode number.
The near-core hypothesis is uniform over all of them, including the
axially scaled Hölder part of the density norm. -/
structure ShellDefect (I : ℕ → Type*) (σ K : ℝ) where
  box : ∀ n, I n → Box
  d : ∀ n, I n → ℕ → ℝ
  positive : 0 < σ
  constant : 0 ≤ K
  nonneg : ∀ n i j, 0 ≤ d n i j
  global : ∀ n i j, d n i j ≤ K / (box n i).radius j ^ 6
  core : ∀ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (i : I n) (j : ℕ),
    (box n i).radius j ≤ B * (box n i).a → (box n i).a^6 * d n i j ≤ ε

namespace ShellDefect
variable (e : ShellDefect I σ K)

def mass (n : ℕ) (i : I n) (j : ℕ) :=
  let b := e.box n i
  b.a^2 * (b.radius j ^ 4 * b.decay σ j * e.d n i j)

theorem rewrite (n : ℕ) (i : I n) (j : ℕ) :
    e.mass n i j = ((2:ℝ)^j)^4 * (ratio σ)^j * ((e.box n i).a^6 * e.d n i j) := by
  dsimp only [mass]
  rw [Box.dyadic,Box.radius]
  ring

theorem nn (n : ℕ) (i : I n) (j : ℕ) : 0 ≤ e.mass n i j := by
  rw [e.rewrite]
  have u := ratio_pos σ
  have v := e.nonneg n i j
  positivity

theorem majorize (n : ℕ) (i : I n) (j : ℕ) :
    e.mass n i j ≤ K * ratio (σ+2)^j := by
  rw [e.rewrite]
  have t := ratio_pos σ
  have l := (e.box n i).pos
  have b : ratio (σ+2) = ratio σ / 2^2 := by
    rw [ratio,ratio,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_neg (by norm_num : (0:ℝ)≤2) (2:ℝ),Real.rpow_two,div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e.global n i j)
    (by positivity : 0 ≤ (e.box n i).a^6)) (by positivity :
      0 ≤ ((2:ℝ)^j)^4 * (ratio σ)^j)).trans_eq
  rw [b,div_pow,←pow_mul (2:ℝ) 2 j, Nat.mul_comm 2 j,pow_mul,Box.radius]
  field_simp

end ShellDefect
end Ricci5.Kummer.MovingCap
