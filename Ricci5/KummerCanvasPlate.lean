import Ricci5.KummerCanvasSlice
import Ricci5.KummerCollarJoint

/-! # Local metric families over the resolved Kummer surface -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

variable [FlatShape]

def plate (S : ℝ) (i : ChartIndex) : Sheet C2 :=
  ⟨fun p => Collar.vertical S p.1 i p.2,fun p => Collar.horizontalMap S p.1 i p.2⟩

theorem plate_regular (h : Mark.Band b) (m : 0 < s) (i : ChartIndex) (x : C2) :
    (plate s i).Regular b x := by
  cases i with
  | window => exact ⟨contDiffAt_const,contDiffAt_const⟩
  | cap t d =>
    exact Collar.cap_smooth (p₀:=(b,x)) (f:=Prod.fst) (A:=Prod.snd) h m
      contDiffAt_fst contDiffAt_snd d

theorem plate_sound (h : Mark.Band b) (m : 0 < s) (i : ChartIndex) (x : C2) :
    (plate s i).Sound b x :=
  ⟨plate_regular h m i x,Collar.vertical_pos h s i x,
    Eventually.of_forall (fun p => Collar.vertical_sym s p.1 i p.2)⟩

theorem stack (i : ChartIndex) (s : ℝ) (b : Spin) (x : C2) :
    decode (BaseMetric.stack (Collar.vertical s b i x)) = (plate s i).product (b,x) := by
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro q
  rw [decode_apply,BaseMetric.value_stack (Collar.vertical_sym _ _ _ _),
    BaseMetric.placed_apply,BaseMetric.placed_apply,Sheet.product,Residual.block_apply,one_mul]
  simp only [height,lateral,flat.symm_apply_apply]
  rfl

end Ricci5.Canvas
