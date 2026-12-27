import Ricci5.KummerCovariantScalarProduct

/-! # The radial and axial contributions to the barrier Laplacian -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

variable (m : ∀ x, Regular g B x)
include m

theorem product_lap (a : Frame X ι) (w : Space X) (n : ContDiff ℝ 2 f) :
    lap a.axial (Relabel.cylinder g) (lift B) (f ∘ v) w = lap a g B f w.2 := by
  have h (y z : Space X) :
      hess0 (Relabel.cylinder g) (lift B) (f ∘ v) w y z = hess0 g B f w.2 (v y) (v z) := by
    rw [hess0,restrict v n,fderiv_comp _ (n.differentiable (by norm_num) _) v.differentiableAt,
      v.fderiv,ContinuousLinearMap.comp_apply,connection m,v_up]
    rfl
  simp only [lap,h,lift,Frame.axial,Fintype.sum_option,Option.elim_none,Option.elim_some,
    sharpBlock_axis,sharpBlock_up,inv_one,one_smul,v_up,v_axis]
  simp [hess0]

theorem axial_lap (a : Frame X ι) (w : Space X) (r : ℝ) :
    lap a.axial (Relabel.cylinder g) (lift B) (fun y => (y.1-r)^2) w = 2 := by
  let g₀ (s : ℝ) := (s-r)^2
  have d : ContDiff ℝ 2 g₀ := by unfold g₀; fun_prop
  have h (y z : Space X) :
      hess0 (Relabel.cylinder g) (lift B) (g₀ ∘ q) w y z =
        fderiv ℝ (fderiv ℝ g₀) w.1 (q y) (q z) := by
    rw [hess0,restrict q d,fderiv_comp _ (d.differentiable (by norm_num) _) q.differentiableAt,
      q.fderiv,ContinuousLinearMap.comp_apply,connection m,q_up,map_zero,sub_zero]
    rfl
  change lap _ _ _ (g₀ ∘ q) w = _
  simp only [lap,h,lift,Frame.axial,Fintype.sum_option,Option.elim_none,Option.elim_some,
    sharpBlock_axis,sharpBlock_up,inv_one,one_smul,q_up,q_axis,map_zero,
    Finset.sum_const_zero,add_zero]
  rw [←second_ray d.contDiffAt]
  have u (s : ℝ) : HasDerivAt (g₀ ∘ ray w.1 1) (2*(w.1+s-r)) s := by
    simpa [g₀,ray,Function.comp_def] using!
      ((((hasDerivAt_id' s).const_add w.1).sub_const r).pow 2)
  rw [show deriv (g₀ ∘ ray w.1 1) = fun s => 2*(w.1+s-r) from funext fun s => (u s).deriv]
  simp

end Ricci5.CovariantScalar
