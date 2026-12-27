import Ricci5.KummerRenderFit

/-! # The stripped first derivative is classically differentiable on each chart -/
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

theorem beta (j : Ix) :
    HasDerivAt (fun t => (P (slide j t z)).spatial.β) ((P z).spatial.d (a.e j)) 0 := by
  have s := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (h.slope i j).fun_smul ((h.vector i).space j))).neg
  simpa only [Pulse.spatial,Shift.β,Shift.d,Pulse.total,Data.neg,Data.total,Data.scale,Pulse.axial,
    slide_zero,neg_apply,sum_apply,bundle_apply,smul_apply,smul_eq_mul] using! s

theorem gradient (j : Ix) :
    HasDerivAt (fun t => (P (slide j t z)).plain.d) ((P z).plain.dd (a.e j)) 0 := by
  have s := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (h.slope i j).fun_smul ((h.vector i).hessian j))).neg
  simpa only [Pulse.plain,Shift.dd,Shift.d,slide_zero,neg_apply,sum_apply,smul_apply,add_apply,
    ContinuousLinearMap.smulRight_apply,smul_smul] using! s

theorem rawA (j : Ix) (x : Space X) :
    HasDerivAt (fun t => (P (slide j t z)).spatial.raw.A x)
      ((P z).spatial.raw.B (a.e j) x) 0 := by
  have d := (up (X:=X)).hasFDerivAt.comp_hasDerivAt _ (h.beta j)
  exact (d.const_smul (q x)).const_add x

theorem rawB (j : Ix) (x y : Space X) :
    HasDerivAt (fun t => (P (slide j t z)).plain.raw.B x y)
      ((P z).plain.raw.C (a.e j) x y) 0 := by
  exact (up.hasFDerivAt.comp_hasDerivAt _ (evald (h.gradient j) x)).const_smul (q y)

end Path

end Ricci5.Render
