import Ricci5.KummerRibbonCover
import Ricci5.KummerRibbonTransport

/-! # Cancellation of mixed derivatives in the bracket of the two lifts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Covers
variable (a : Covers H K ψ (u.value,x)) (m : H.Regular u.value x)
    (n : K.Regular u.value (ψ (u.value,x)))
include a m n

theorem curl_eq (v w : Spin) :
    push ψ (u.value,x) (curl H (u.value,x) v w) =
      curl K (pad ψ (u.value,x)) v w := by
  let p := (u.value,x)
  have d (v w : Spin) := a.flow_d (m.2.differentiableAt (by simp))
    (n.2.differentiableAt (by simp)) (flow H p v) w
  simp only [p,a.path] at d
  have e := a.smooth.isSymmSndFDerivAt (by simp) (flow H p v) (flow H p w)
  simp only [curl,d,p] at *
  rw [e,add_sub_add_right_eq_sub]
  change fderiv ℝ ψ _ (0,_ - _) = fderiv ℝ ψ _ (0,_) - fderiv ℝ ψ _ (0,_)
  rw [←map_sub,Prod.mk_sub_mk,sub_self]

theorem vector_eq (y : Space X) :
    vector K u (ψ (u.value,x)) (ferry ψ (u.value,x) y) =
    push ψ (u.value,x) (vector H u x y) +
      fderiv ℝ (fderiv ℝ ψ) (u.value,x) (flow H (u.value,x) u.speed) (0,y.2) := by
  let p := (u.value,x)
  have d := a.flow_d (m.2.differentiableAt (by simp))
    (n.2.differentiableAt (by simp)) (0,y.2) u.speed
  rw [a.pad_d] at d
  change y.1 • curl K (pad ψ p) u.slope u.speed +
    fderiv ℝ K.lift (pad ψ p) (0,fderiv ℝ ψ p (0,y.2)) u.speed = _
  have e := a.smooth.isSymmSndFDerivAt (by simp) (0,y.2) (flow H p u.speed)
  dsimp only [p] at *
  rw [d,←curl_eq a m n,e,vector,push,push,push,←add_assoc]
  rw [←map_smul,←map_add,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]

end Covers

end Ricci5.Ribbon
