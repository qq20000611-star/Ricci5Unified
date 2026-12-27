import Ricci5.KummerRibbonBracket

/-! # The material derivative under a time-dependent change of coordinates -/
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

theorem differentiated (w : Spin × X) (y z : X) :
    fderiv ℝ H.metric (u.value,x) w y z =
      fderiv ℝ K.metric (pad ψ (u.value,x)) (fderiv ℝ (pad ψ) (u.value,x) w)
        (push ψ (u.value,x) y) (push ψ (u.value,x) z) +
      K.metric (pad ψ (u.value,x)) (fderiv ℝ (fderiv ℝ ψ) (u.value,x) w (0,y))
        (push ψ (u.value,x) z) +
      K.metric (pad ψ (u.value,x)) (push ψ (u.value,x) y)
        (fderiv ℝ (fderiv ℝ ψ) (u.value,x) w (0,z)) := by
  have h := evald (evald (line (m.1.differentiableAt (by simp)) w) y) z
  have k := ((a.chain (g:=K.metric) (n.1.differentiableAt (by simp)) w).clm_apply
    (a.push_d w y)).clm_apply (a.push_d w z)
  simp only [ray_zero,add_apply] at k
  exact h.unique (k.congr_of_eventuallyEq (by
    filter_upwards [(ray_tendsto (u.value,x) w).eventually a.metric] with r j
    exact j y z))

theorem material_pull (y z : Space X) :
    material H u x y z =
    material K u (ψ (u.value,x)) (ferry ψ (u.value,x) y) (ferry ψ (u.value,x) z) := by
  rw [material,material,differentiated a m n,a.path,vector_eq a m n,vector_eq a m n]
  simp only [a.metric.self_of_nhds,map_add,add_apply,ferry,pad]
  ring

end Covers

end Ricci5.Ribbon
