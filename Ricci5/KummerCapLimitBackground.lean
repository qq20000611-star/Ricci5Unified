import Ricci5.KummerCapLimitEquation

/-! # Metric and inverse for the time independent product geometry -/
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

variable [FlatShape]

def background (V : ALE.Spin) := Horizon.tensor (CapLens.metric 1 (V,0))

theorem background_at (V : ALE.Spin) (w : Space5) :
    background V w = build (stack (Mark.affine V (lateral (eu w)))) := by
  simp [background,Horizon.tensor,CapLens.metric]

theorem background_smooth (h : Mark.Band V) (w : Space5) :
    ContDiffAt ℝ 2 (background V) w := by
  have l := (CapLens.regular h 1 0 (eu w)).comp w
    ((contDiffAt_const (c:=(V,(0:C2)))).prodMk eu.contDiff.contDiffAt)
  exact (Horizon.base_smooth (H:=fun x => CapLens.metric 1 (V,0) (eu x)) l).of_le (by simp)

theorem background_metric (h : Mark.Band V) (z : Y) :
    (spatial (background V) (eu.symm z.2)).Metric (Heart.state V z).2 := by
  have a := CapLens.definite h 1 0 z.2
  change (spatial (background V) (eu.symm z.2)).Metric (build (CapLens.metric 1 (V,0) z.2)).inverse
  rw [Horizon.inverse_eq (f:=CapLens.metric 1 (V,0)) a]
  have e : (spatial (background V) (eu.symm z.2)).val = build (CapLens.metric 1 (V,0) z.2) := by
    simp [spatial,Jet.val,background,Horizon.tensor]
  refine ⟨spatial_sym (background_smooth h _) (Eventually.of_forall
    fun x => build_sym _),?_,?_,?_⟩ <;> rw [e]
  · exact Spatial.positive a
  · exact (Spatial.dual a).2
  · exact (Spatial.dual a).1

end Ricci5.CapLimit
