import Ricci5.KummerEulerJac
import Ricci5.KummerMarkedSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Euler pullback of the mixed Pfaffian for one radial differential. The volume ratio is signed. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


open private pfForm from Ricci5.KummerWedgeCoordinates
open IndependentMarking

theorem euler_pf {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (B : Forms.Two) :
    pf (fun u v => B ![u,v]) (eulerAxes a x) =
      -((x 0)^3 * Real.sin (x 1) / 2) * formPf B := by
  let W := pfForm B.toAlternatingMap
  have e : (⇑tangentBasis) = oriented := funext tangentBasis_val
  change W (eulerAxes a x) = _ * W oriented
  rw [W.eq_smul_basis_det tangentBasis]
  simp only [AlternatingMap.smul_apply,smul_eq_mul, ← e,Module.Basis.det_self,euler_det ha hx]
  ring

def eulerWedge (v : Fin 4 → C2) (b : C2 →L[ℝ] ℝ) (B : Forms.Two) :=
  b (v 1) * B ![v 2,v 3] - b (v 2) * B ![v 1,v 3] + b (v 3) * B ![v 1,v 2]

theorem radial_pf_cross {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (ξ b : C2 →L[ℝ] ℝ) (B : Forms.Two)
    (z1 : ξ (eulerAxes a x 1) = 0) (z2 : ξ (eulerAxes a x 2) = 0)
    (z3 : ξ (eulerAxes a x 3) = 0) :
    ((x 0)^3 * Real.sin (x 1) / 2) * formPfCross (simpleTwo ξ b) B =
      - ξ (eulerAxes a x 0) * eulerWedge (eulerAxes a x) b B := by
  have t := euler_pf ha hx (simpleTwo ξ b+B)
  have s := euler_pf ha hx (simpleTwo ξ b)
  have r := euler_pf ha hx B
  simp only [pf,ContinuousAlternatingMap.add_apply,simpleTwo_eval,z1,z2,z3] at t s r
  unfold formPfCross eulerWedge
  linear_combination t - s - r


end Ricci5.Kummer.EHBolt
