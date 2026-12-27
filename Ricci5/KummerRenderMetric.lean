import Ricci5.KummerRenderLift
import Ricci5.KummerRenderInvert

/-! # Differentiating the sheared metric and the regularized slot -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

namespace Path
variable (h : Path a P z)
include h

theorem base (f : Material a F z) (i : Ix) :
    HasDerivAt (fun t => ((P (slide i t z)).spatial.coord (spatial (F (slide i t z)))).val)
      (((P z).spatial.coord (spatial (F z))).d (a.e i)) 0 := by
  apply lift a; intro x
  apply lift a; intro y
  have s := ((f.space i).clm_apply (h.rawA i x)).clm_apply (h.rawA i y)
  simp only [slide_zero,add_apply] at s
  exact s

theorem stripped (f : Material a F z) (i : Ix) :
    HasDerivAt (fun t => Stripped.gradient (spatial (F (slide i t z))) (P (slide i t z)).plain.raw)
      (Stripped.second (spatial (F z)) (P z).spatial.raw (P z).plain.raw (a.e i)) 0 := by
  apply lift a; intro x
  apply lift a; intro y
  apply lift a; intro v
  have s := (((evald (f.hessian i) x).clm_apply (h.rawA i y)).clm_apply (h.rawA i v)).add
    (((f.space i).clm_apply (h.rawB i x y)).clm_apply (h.rawA i v))
  have e := s.add (((f.space i).clm_apply (h.rawA i y)).clm_apply (h.rawB i x v))
  simp only [slide_zero,add_apply] at e
  simp only [Stripped.second_apply,Stripped.gradient,LinearJet.act_d]
  convert e using 1
  · rfl
  · simp only [spatial,Jet.d,Jet.dd,Jet.val]
    ring

end Path

end Ricci5.Render
