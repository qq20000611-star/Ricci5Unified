import Ricci5.KummerShellEnergyFactor
import Ricci5.KummerProfilePartial

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The factored energy error is smooth also at amplitude zero.
Real polarization gives the corresponding smooth matrix profile. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
local notation "D" => partialDeriv
local notation "ω" => (⊤ : ℕ∞)

open Annular

def excessMatrix (w : Variables) :=
  polar (excess w.1.1 w.1.2 (coord.symm w.2))

theorem excess_smooth {w : Variables} (ht : 0≤w.1.1)
    (hb : 0<flatNorm (coord.symm w.2)) (v : C2) :
    ContDiffAt ℝ ω (fun z : Variables => excess z.1.1 z.1.2 (coord.symm z.2) v) w := by
  let b : Variables → ℝ := fun z => flatNorm (coord.symm z.2)
  have dt : ContDiffAt ℝ ω (fun z : Variables => z.1.1) w := contDiffAt_fst.comp w contDiffAt_fst
  have ds : ContDiffAt ℝ ω (fun z : Variables => z.1.2) w := contDiffAt_snd.comp w contDiffAt_fst
  have dz : ContDiff ℝ ω (fun z : Variables => coord.symm z.2) :=
    coord.symm.contDiff.comp contDiff_snd
  have db : ContDiff ℝ ω b := flatNorm_smooth.comp dz
  have dq := (momentum_smoothAt (z:=(w.1.1,w.1.2,b w)) ht hb).comp w
      (dt.prodMk (ds.prodMk db.contDiffAt))
  have de := (slope_smoothAt (z:=(w.1.2,b w)) hb).comp w (ds.prodMk db.contDiffAt)
  have du : ContDiffAt ℝ ω (fun z : Variables => increment z.1.1 z.1.2 (b z)) w :=
    (Radial.cutoff_smooth.contDiffAt.comp w (ds.mul db.contDiffAt)).div
      (dq.add db.contDiffAt) (add_pos (momentum_posN ht hb _) hb).ne'
  have da : ContDiff ℝ ω (fun z : Variables => Complex.normSq (area (coord.symm z.2) v)) := by
    unfold area
    fun_prop
  have dc : ContDiff ℝ ω (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have dr : ContDiff ℝ ω (fun z : Variables => Complex.normSq (radialLinear (coord.symm z.2) v)) := by
    unfold radialLinear
    fun_prop
  exact ((du.div (db.contDiffAt.pow 2) (pow_ne_zero 2 hb.ne')).mul da.contDiffAt).add
    ((((db.contDiffAt.mul de).sub du).div (db.contDiffAt.mul dq)
      (mul_pos hb (momentum_posN ht hb _)).ne').mul dr.contDiffAt)

theorem excessMatrix_smooth {w : Variables} (ht : 0≤w.1.1)
    (hb : 0<flatNorm (coord.symm w.2)) (i j : I) :
    ContDiffAt ℝ ω (fun z => excessMatrix z i j) w :=
  (((excess_smooth ht hb _).sub (excess_smooth ht hb _)).sub (excess_smooth ht hb _)).div_const _

theorem annulus_factor (P : BackgroundScale) {r M : ℝ} (hr : 0<r) {x : E}
    (hb : 0<flatNorm (coord.symm x)) (hm : 2<M*flatNorm (coord.symm x)) :
    annulus P (r • x) - 1 =
      (P.a/r)^4 • excessMatrix (((P.a/r)^4,min (r^2/P.S) M),x) := by
  ext i j
  rw [Matrix.sub_apply,annulus,map_smul,← polar_flat,Matrix.smul_apply,smul_eq_mul,excessMatrix]
  let u := coord.symm (ax i)
  let v := coord.symm (ax j)
  simp only [polar]
  linear_combination (cone_excess P hr hb hm (u+v)) / 2 - (cone_excess P hr hb hm u) / 2 -
    (cone_excess P hr hb hm v) / 2

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
