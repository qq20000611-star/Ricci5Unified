import Ricci5.KummerFoliationStack

/-! # Restriction of a genuine spatial jet to an axial slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H P : Space X → Form X} {W : Space X → X} {p : Space X} {x y z : X}
  {A : Space X → Sharp X} {I : Type*} [Fintype I] {f : Frame X I}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space X → E}

omit [FiniteDimensional ℝ X] in
theorem inc (p : Space X) : HasFDerivAt (fun y : X => (p.1,y)) up p.2 :=
  (hasFDerivAt_const p.1 p.2 (𝕜:=ℝ)).prodMk (hasFDerivAt_id p.2)

omit [FiniteDimensional ℝ X] in
theorem along (d : DifferentiableAt ℝ F p) (v : X) :
    fderiv ℝ (leaf F p.1) p.2 v = fderiv ℝ F p (up v) :=
  DFunLike.congr_fun (d.hasFDerivAt.comp _ (inc p)).fderiv v

omit [FiniteDimensional ℝ X] in
theorem twice (d : ContDiffAt ℝ 2 F p) (u v : X) :
    fderiv ℝ (fderiv ℝ (leaf F p.1)) p.2 u v = fderiv ℝ (fderiv ℝ F) p (up u) (up v) := by
  have a : ContDiffAt ℝ 2 (leaf F p.1) p.2 :=
    d.comp _ (f:=fun y : X => (p.1,y)) (by fun_prop)
  have b : ContDiffAt ℝ 1 (fderiv ℝ (leaf F p.1)) p.2 := a.fderiv_right (by norm_num)
  have c : ContDiffAt ℝ 1 (fderiv ℝ F) p := d.fderiv_right (by norm_num)
  have e := evald (line (b.differentiableAt one_ne_zero) u) v
  have t : HasDerivAt (fun s => (p.1,ray p.2 u s)) (up u) 0 :=
    (hasDerivAt_const (0:ℝ) p.1).prodMk (ray_diff p.2 u)

  have f : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (p.1,ray p.2 u 0) :=
    by rw [ray_zero]; exact (c.differentiableAt one_ne_zero).hasFDerivAt
  have g := evald (f.comp_hasDerivAt 0 t) (up v)
  refine (e.congr_of_eventuallyEq ?_).unique g
  have r : Tendsto (fun s => (p.1,ray p.2 u s)) (𝓝 0) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (ray_tendsto _ _)
  filter_upwards [r.eventually (d.eventually (by simp))] with s h
  exact (along (h.differentiableAt (by norm_num)) v).symm

theorem restrict (d : ContDiffAt ℝ 2 H p) :
    (bundleJet H p).leaf = spatial (leaf H p.1) p.2 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    exact vertical H p u v
  · ext u v w
    change (bundleJet H p).d (up u) (up v) (up w) = fderiv ℝ (leaf H p.1) p.2 u v w
    rw [along (d.differentiableAt (by norm_num)),vertical_d (d.differentiableAt (by norm_num))]
  · ext u v w z
    change (bundleJet H p).dd (up u) (up v) (up w) (up z) =
      fderiv ℝ (fderiv ℝ (leaf H p.1)) p.2 u v w z
    rw [twice d,stack_second d,embed_apply,v_up,v_up]

end Ricci5.Foliation
