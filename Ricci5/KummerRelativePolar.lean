import Ricci5.KummerShellMatrixProfile

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint regularity of the normalized cone metric in the relative
scale, the two shell parameters and the physical coordinates. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart Annular
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

def relativePolar (t s b : ℝ) (x : E) : Square :=
  polar (flatEnergy (momentumN (t*b^4) s (flatNorm (coord.symm x)))
    (densityN (t*b^4) s (flatNorm (coord.symm x))) (coord.symm x))

local notation "U" => ℝ × ((ℝ × ℝ) × E)
local notation "ω" => (⊤ : ℕ∞)

theorem relativeEnergy_smooth {z : U} (ht : 0 ≤ z.2.1.1)
    (hw : 0 < flatNorm (coord.symm z.2.2)) (v : C2) :
    ContDiffAt ℝ ω (fun u : U =>
      flatEnergy (momentumN (u.2.1.1*u.1^4) u.2.1.2 (flatNorm (coord.symm u.2.2)))
        (densityN (u.2.1.1*u.1^4) u.2.1.2 (flatNorm (coord.symm u.2.2)))
        (coord.symm u.2.2) v) z := by
  let w : U → ℝ := fun u => flatNorm (coord.symm u.2.2)
  let t : U → ℝ := fun u => u.2.1.1*u.1^4
  let s : U → ℝ := fun u => u.2.1.2
  have ht' : 0 ≤ t z := mul_nonneg ht (by positivity)
  have dt : ContDiffAt ℝ ω t z := by unfold t; fun_prop
  have ds : ContDiffAt ℝ ω s z := by unfold s; fun_prop
  have dx : ContDiff ℝ ω (fun u : U => coord.symm u.2.2) :=
    coord.symm.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have dw : ContDiff ℝ ω w := flatNorm_smooth.comp dx
  have dq := (momentum_smoothAt (z := (t z,s z,w z)) ht' hw).comp z
    (dt.prodMk (ds.prodMk dw.contDiffAt))
  have de := (slope_smoothAt (z := (s z,w z)) hw).comp z (ds.prodMk dw.contDiffAt)
  have dd : ContDiffAt ℝ ω (fun u => densityN (t u) (s u) (w u)) z :=
    contDiffAt_const.add (dt.mul de)
  have da : ContDiff ℝ ω (fun u : U => Complex.normSq (area (coord.symm u.2.2) v)) := by
    unfold area
    fun_prop
  have dc : ContDiff ℝ ω (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have dr : ContDiff ℝ ω (fun u : U => Complex.normSq (radialLinear (coord.symm u.2.2) v)) := by
    unfold radialLinear
    fun_prop
  exact ((dq.div (dw.contDiffAt.pow 2) (pow_ne_zero 2 hw.ne')).mul da.contDiffAt).add
    ((dd.div dq (momentum_posN ht' hw (s z)).ne').mul dr.contDiffAt)

theorem relativePolar_smooth {z : ℝ × ((ℝ × ℝ) × E)} (ht : 0 ≤ z.2.1.1)
    (hw : 0 < flatNorm (coord.symm z.2.2)) (i j : I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ × ((ℝ × ℝ) × E) =>
      relativePolar u.2.1.1 u.2.1.2 u.1 u.2.2 i j) z :=
  (((relativeEnergy_smooth ht hw _).sub (relativeEnergy_smooth ht hw _)).sub
    (relativeEnergy_smooth ht hw _)).div_const _

end Ricci5.Kummer.RealGeometry

