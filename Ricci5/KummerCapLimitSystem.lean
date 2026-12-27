import Ricci5.KummerCapLimitProduct

/-! # The product Lichnerowicz equation including the entire zero section -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLimit

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack)
open AxialRate (velocity accel first)
open Reframe (lift)
variable {U : Bool → J → Field} {F : J → Field} {x : E} {z : Y} {p₁ q : C2}
    {t r s u T M : ℝ} {V : ALE.Spin} {j : J} {d : Bool}

open Kummer.Residual EguchiHanson
open HeatGauge (eu)
open Spatial (standard)
open BoltFrame (encode)
variable {m n y : Space4} {w₁ w₂ : Space Space4}

namespace Model
variable [FlatShape] (k : Model V T M U)
include k

theorem tensor_smooth (a : t < T) (d : Bool) : ContDiff ℝ 2 (tensor (U d) t) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    Relabel.read_smooth EndLocal.split.contDiff.contDiffAt
      (field_smooth (fun i => k.slice a d i _))

theorem product (a : t < T) (d : Bool) (u : ℝ) (m : Space4)
    {ι : Type*} [Fintype ι] (b : Residual.Frame Space4 ι) (y r : Space Space4) :
    value (velocity (U d) (place t u (encode.symm m))) (axes y) (axes r) =
      lich b.axial ((spatial (BoltFrame.metric V) m).product 1)
        (sharpBlock 1 (BoltFrame.sharp V m)) (spatial (tensor (U d) t) (u,m)) y r := by
  have l := (BoltFrame.metric_regular k.band m).smooth
  have h := Jet.Metric.product 1 (BoltFrame.metric_regular k.band m).metric one_pos
  rw [←Relabel.cylindrical u l] at h ⊢
  have e := k.intrinsic a d EndLocal.split b.axial (φ:=EndLocal.split)
    EndLocal.split.contDiff.contDiffAt (by rw [ContinuousLinearEquiv.fderiv]; exact EndLocal.split.injective)
    (Filter.EventuallyEq.of_eq (background_axes V)) (Relabel.cylinder_smooth u l) h y r
  rw [ContinuousLinearEquiv.fderiv] at e
  exact e

end Model

end Ricci5.CapLimit
