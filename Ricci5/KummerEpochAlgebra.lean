import Ricci5.KummerEpochDrift
import Ricci5.KummerEpochValue
import Ricci5.KummerEpochLift

/-! # Dependence of the corrected velocity on first derivatives -/
set_option maxHeartbeats 160000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Balance (Data Axial)
open Render (Material)
open Upgrade (slide)
open Pencil (along first second ticks data)
variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] {f : Spin × C2 → W₀}

open Kummer.Residual (Shift)
def datum (H : Sheet C2) (p : Param) : DriftData :=
  let f := H.product p.1.1
  let a := (p.1.1,p.2)
  ((f,lift H.product a,0),
    (-(∑ i, p.2 i • H.column i p.1.1),-(∑ i, p.2 i • lift (H.column i) a),0),
    f.inverse,(metric H p.1).inverse)

omit [FlatShape] in
theorem reduce (P : Balance.Pulse C2 (Fin 3)) (G : Jet Room) (d a : Sharp Room) :
    P.clean frame G d (P.spatial.sharp a) =
    velocity ((G.val,G.d,0),(P.spatial.β,P.plain.d,0),d,a) := by
  let T : Shift C2 := (P.spatial.β,P.plain.d,0)
  let H : Jet Room := (G.val,G.d,0)
  have h : (P.plain.coord G).d = (T.coord H).d := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    apply ContinuousLinearMap.ext
    intro v
    rw [Shift.coord,Shift.coord,Residual.LinearJet.act_d,Residual.LinearJet.act_d]
    simp only [Shift.raw_A,Shift.raw_B]
    rfl
  change Balance.Adjust.velocity frame (P.spatial.sharp a) (P.spatial.sharp d)
    (P.plain.coord G).d = Balance.Adjust.velocity frame (T.sharp a) (T.sharp d) (T.coord H).d
  rw [h]
  rfl

omit [FlatShape] in
theorem velocity_eq (H : Sheet C2) (u : Stroke) (x : C2)
    (g : H.Regular u.value x) (h : Fibre) :
    let P := H.pulse u x
    let f := H.back u x
    P.clean frame f f.val.inverse (P.spatial.sharp (f.val+decoder h).inverse) =
      velocity (datum H (((u.value,x),h),u.slope)) := by
  have a (i : Fin 3) : ContDiffAt ℝ ∞ (H.column i) (u.value,x) :=
    g.2.clm_apply contDiffAt_const
  have q (i : Fin 3) : ((H.pulse u x).vector i).d = lift (H.column i) ((u.value,x),u.slope) :=
    first_eq (a i)
  have d : (H.back u x).d = lift H.product ((u.value,x),u.slope) :=
    first_eq (Sheet.smooth_product g)
  dsimp only
  rw [reduce,Sheet.back_val,d]
  apply congrArg velocity
  have j : (H.pulse u x).plain.d = -∑ i, u.slope i • lift (H.column i) ((u.value,x),u.slope) := by
    simp only [← q]
    rfl
  rw [j]
  rfl

end Ricci5.Epoch
