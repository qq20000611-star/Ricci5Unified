import Ricci5.KummerCoframeSymmetric

/-! # Exact change of two-jets without a third derivative of the map -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

namespace Adapted
variable (b : Adapted F R S g h p)
include b

variable [FiniteDimensional ℝ V]

def transfer (a : Frame V I) (J : V ≃L[ℝ] V) : Change V where
  J := J
  K := fderiv ℝ (fderiv ℝ F) p
  T := fderiv ℝ (fderiv ℝ (lift F R)) p
  sym := b.base.isSymmSndFDerivAt (by norm_num)
  sym₁ t x y := congrArg (fun A : Lin V V => A y)
    ((b.smooth a).isSymmSndFDerivAt (by norm_num) t x)
  sym₂ := b.symmetric a

theorem pulls (a : Frame V I) (J : V ≃L[ℝ] V)
    (hj : J.toContinuousLinearMap = fderiv ℝ F p) :
    (b.transfer a J).Pulls (spatial g (F p)) (spatial h p) := by
  have eq (v : V) : J v = fderiv ℝ F p v := DFunLike.congr_fun hj v
  constructor
  · intro x y
    have e := b.metric.self_of_nhds x y
    rw [b.at_base] at e
    change _ = g (F p) (J x) (J y)
    rw [eq,eq]
    exact e
  · intro x y z
    have e := b.toBasic.first x y z
    rw [b.at_base,b.at_first,b.at_first] at e
    dsimp only [transfer,spatial,Jet.d,Jet.val]
    rw [eq,eq,eq]
    exact e
  intro t x y z
  have u := line ((b.source.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero) t
  have v := along_comp (b.base.differentiableAt (by norm_num))
    (b.target.differentiableAt (by norm_num)) t
  have w := along_comp (b.base.differentiableAt (by norm_num))
    ((b.target.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero) t
  have i := line ((b.base.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero) t
  have j := line (b.toBasic.smooth.differentiableAt one_ne_zero) t
  have k := line (((b.smooth a).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero) t
  have h₁ := ((w.clm_apply (evald i x)).clm_apply (evald j y)).clm_apply (evald j z)
  have h₂ := (v.clm_apply (evald (evald k x) y)).clm_apply (evald j z)
  have h₃ := (v.clm_apply (evald j y)).clm_apply (evald (evald k x) z)
  have step := (h₁.add h₂).add h₃
  have res := (evald (evald (evald u x) y) z).unique (step.congr_of_eventuallyEq
    (((ray_tendsto p t).eventually b.toBasic.near).mono fun _ d => d.first x y z))
  dsimp only [transfer,spatial,Jet.d,Jet.dd,Jet.val]
  simp only [eq]
  simp only [ray_zero,add_apply,b.at_base,b.at_operator] at res
  linarith only [res]

end Adapted

end Ricci5.Coframe
