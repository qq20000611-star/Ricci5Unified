import Ricci5.KummerFluidPath
import Ricci5.KummerCliffActual

/-! # A representative in a recentered spatial chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback Change)
open BaseMetric (placed tangent height lateral)
open HeatGauge (eu)
open Canvas (Room frame decode sample point sectionAt plate)
open AxialFamily (patch fits)
open Nonlinear (Solution)
open Epoch (stop region line perturb law)
open Osculate (Curve)
variable [FlatShape] {L : Kummer.Main.Setup} {l : ℝ} {A : Site}
  {z : Y} {t : ℝ} {X : FiveManifold} {p : Room}

variable (s₀ : Solution L l)

def source (A : Site) (z : Y) :=
  Mount.coat (Osculate.actual (plate patch A.index) (path s₀ z))
    (Osculate.moving (plate patch A.index) (path s₀ z) +
      sectionAt (perturb s₀ A) z.1 (height z.2))

theorem source_eq (A : Site) (z : Y) (p : Room) :
    source s₀ A z p = (Weld.state s₀ A (z.1,point (height z.2) p)).g.val := by
  let H := plate patch A.index
  let y := (z.1,point (height z.2) p)
  have u : line s₀ y = path s₀ z p.1 := by
    simp only [Epoch.line,path,y,Canvas.point_apply,height,flat.symm_apply_apply]
  have k : lateral y.2 = p.2 := by
    simp only [y,lateral,Canvas.point_apply,flat.symm_apply_apply]
  change _ = ((H.shear (line s₀ y) (lateral y.2)).coord
    (H.back (line s₀ y) (lateral y.2) + sample (perturb s₀ A) y)).val
  rw [u,k]
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  rw [Kummer.Residual.Shift.coord,Kummer.Residual.LinearJet.act_val,
    Kummer.Residual.Shift.raw_A,Pencil.Sheet.shear_val]
  change _ = ((H.back (path s₀ z p.1) p.2).val + (sample (perturb s₀ A) y).val) _ _
  rw [Pencil.Sheet.back_val,Canvas.sample_val]
  rfl

end Ricci5.Fluid
