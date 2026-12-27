import Ricci5.SchauderChartLocalization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact Hessian scaling for the localized coordinate potential and
transfer of a gained derivative back across its inverse chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Metric
open scoped ContDiff
namespace Ricci5.Analysis
open Ricci5.Kummer.Variational
private abbrev X := EuclideanSpace ℝ (Fin 4)

theorem clipped_hessian_at (p : X) (r : ℝ) {f : X → ℝ} {x : X}
    (hx : x∈ball (0:X) 2) (hf : ContDiffAt ℝ 2 f (p+r • x)) (v w : X) :
    fderiv ℝ (fderiv ℝ (fun y => f (clippedChart p r y)-f p)) x v w =
      r^2*fderiv ℝ (fderiv ℝ f) (p+r • x) v w := by
  let T (y : X) := p+r • y
  let L : X →L[ℝ] X := r • ContinuousLinearMap.id ℝ X
  have diff : fderiv ℝ T=fun _ => L := by
    funext y
    change fderiv ℝ (fun z => p+L z) y=L
    rw [fderiv_const_add,L.fderiv]
  have agree : (fun y => f (clippedChart p r y)-f p) =ᶠ[𝓝 x] (fun y => f (T y)-f p) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y h
    rw [clippedChart_inside _ _ (ball_subset_closedBall h)]
  have noConst : fderiv ℝ (fun y => f (T y)-f p)=fderiv ℝ (f ∘ T) :=
    funext (fun _ => fderiv_sub_const (f:=f ∘ T) _)
  have st : ContDiffAt ℝ 2 T x := by dsimp [T]; fun_prop
  have chain := hessian_comp st hf
  rw [diff,(hasFDerivAt_const L x).fderiv] at chain
  rw [((agree.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)).eq_of_nhds,noConst,chain]
  simp [transportedHessian,L,T,pow_two,mul_assoc]

theorem rescale_derivative_back (p : X) {r : ℝ} (hr : 0<r) (f : X → ℝ)
    (sm : ContDiffAt ℝ 3 (fun x => f (clippedChart p r x)-f p) 0) : ContDiffAt ℝ 3 f p := by
  let S (y : X) := r⁻¹ • (y-p)
  have sp : S p=0 := by simp [S]
  have ss : ContDiffAt ℝ 3 S p := by dsimp [S]; fun_prop
  have cf := sm
  rw [←sp] at cf
  apply ((cf.comp p ss).add (contDiffAt_const (c:=f p))).congr_of_eventuallyEq
  filter_upwards [ss.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
    (show S p∈ball (0:X) 2 by simp [sp]))] with y hy
  change f y=f (clippedChart p r (S y))-f p+f p
  rw [clippedChart_inside _ _ (ball_subset_closedBall hy)]
  simp [S,smul_smul,hr.ne',add_comm p]

end Ricci5.Analysis
