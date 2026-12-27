import Ricci5.KummerPolarChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Joint radial and angular continuity of the pulled-back exterior derivative away from the two poles. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open Ricci5.EguchiHanson EHBolt

def regularBox (P : BackgroundScale) : Set (ℝ × Link.Angle) :=
  {z | z.1 ∈ radiiCell P.a P.S ∧ z.2.1 ∈ Ioo (0:ℝ) Real.pi}

theorem regularBox_meas (P : BackgroundScale) : MeasurableSet (regularBox P) :=
  ((radial_cell_meas _ _).preimage measurable_fst).inter
    (measurableSet_Ioo.preimage (measurable_fst.comp measurable_snd))

theorem exterior_joint (P : BackgroundScale) (b : Tip) {w : RealCovector} (hw : SmoothCovector w)
    (j : Fin 3) :
    ContinuousOn (fun z : ℝ × Link.Angle =>
      Link.exterior (linkPull P.a z.1 (.cap b false) w) j z.2) (regularBox P) := by
  let i := ChartIndex.cap b false
  let α := pullOne (eulerPoint P.a) (covChart w i)
  let X := fun z : ℝ × Link.Angle => coords z.1 z.2
  have cx : Continuous X := by
    apply continuous_pi
    intro l
    fin_cases l <;> simp [X,coords] <;> fun_prop
  have sm (z) (hz : z ∈ regularBox P) : ContDiffAt ℝ ∞ α (X z) := by
    have hx : X z ∈ EguchiHanson.chart P.a := ⟨hz.1.1,hz.2⟩
    have hy : eulerPoint P.a (X z) ∈ i.domain := euler_inside P hx hz.1.2
    exact pullOne_smoothAt (euler_smooth P.ha hx) (hw (i.atParam ⟨_,hy⟩))
  let D (l m : Fin 4) := fun z => fderiv ℝ α (X z) (EHBolt.axis l) (EHBolt.axis m)
  have cd (l m : Fin 4) : ContinuousOn (D l m) (regularBox P) := by
    intro z hz
    exact ((((sm z hz).continuousAt_fderiv (by simp)).comp cx.continuousAt).clm_apply
      continuousAt_const |>.clm_apply continuousAt_const).continuousWithinAt
  fin_cases j
  · refine ((cd 2 3).sub (cd 3 2)).congr ?_
    intro z hz
    have hd := (sm z hz).differentiableAt (by simp)
    exact congrArg₂ (· - ·) (slice_dy hd 2) (slice_dz hd 1)
  · refine ((cd 3 1).sub (cd 1 3)).congr ?_
    intro z hz
    have hd := (sm z hz).differentiableAt (by simp)
    exact congrArg₂ (· - ·) (slice_dz hd 0) (slice_dx hd 2)
  · refine ((cd 1 2).sub (cd 2 1)).congr ?_
    intro z hz
    have hd := (sm z hz).differentiableAt (by simp)
    exact congrArg₂ (· - ·) (slice_dx hd 1) (slice_dy hd 0)

end Ricci5.Kummer.Forms.IndependentMarking
