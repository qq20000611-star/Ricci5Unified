import Ricci5.KummerCapLimitTransport

/-! # The constant product coordinates based on each bolt chart -/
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

def axes (w : Space Space4) := flat (encode.symm w.2,w.1)

theorem mapped (w : Space Space4) : eu (EndLocal.split w) = axes w := rfl

def tensor (F : J → Field) (t : ℝ) :=
  Relabel.read EndLocal.split (ProductAtlas.field F t)

theorem tensor_at (F : J → Field) (t : ℝ) (w y z : Space Space4) :
    tensor F t w y z = value (live F (t,axes w)) (axes y) (axes z) := by
  simp only [tensor,Relabel.read,ContinuousLinearEquiv.fderiv,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe,ProductAtlas.field,mapped]
  change build _ (EndLocal.split y) (EndLocal.split z) =
    build _ (eu.symm (eu (EndLocal.split y))) (eu.symm (eu (EndLocal.split z)))
  rw [eu.symm_apply_apply,eu.symm_apply_apply]

variable [FlatShape]

theorem background_axes (V : ALE.Spin) :
    Relabel.cylinder (BoltFrame.metric V) = Relabel.read EndLocal.split (background V) := by
  funext w
  apply ContinuousLinearMap.ext; intro y
  apply ContinuousLinearMap.ext; intro z
  rw [Relabel.read,ContinuousLinearEquiv.fderiv,ContinuousLinearMap.bilinearComp_apply,
    background_at]
  have a (x : Space Space4) : eu.symm (axes x) = EndLocal.split x :=
    eu.symm_apply_apply _
  change Residual.block 1 (BoltFrame.metric V w.2) y z =
    build (stack (Mark.affine V (lateral (axes w)))) (EndLocal.split y) (EndLocal.split z)
  rw [←a,←a z]
  change _ = value (stack _) (axes y) (axes z)
  rw [BaseMetric.value_stack (Mark.affine_symm _ _),block_apply]
  simp only [axes,lateral,height,flat.symm_apply_apply,one_mul]
  rfl

end Ricci5.CapLimit
