import Ricci5.CompactChartJets
import Ricci5.KummerChartHolderHessian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Localize by reparametrizing the independent variable. On the entire
double unit ball the map is precisely the affine scaling, and outside the
triple ball the normalized potential and every derivative vanish. -/
noncomputable section
open Set Filter Function Topology Metric
open scoped NNReal ContDiff
namespace Ricci5.Analysis
open Ricci5.Kummer.Variational
private abbrev X := EuclideanSpace ℝ (Fin 4)

private def chartBump : ContDiffBump (0:X) := ⟨2,3,by norm_num,by norm_num⟩

def clippedChart (p : X) (r : ℝ) (x : X) := p+r • ((chartBump x) • x)

theorem clippedChart_smooth (p : X) (r : ℝ) : ContDiff ℝ ∞ (clippedChart p r) :=
  by
    unfold clippedChart
    have hb : ContDiff ℝ ∞ (fun x : X => chartBump x) := chartBump.contDiff
    fun_prop

theorem clippedChart_inside (p : X) (r : ℝ) {x : X} (hx : x∈closedBall (0:X) 2) :
    clippedChart p r x=p+r • x := by simp [clippedChart,chartBump.one_of_mem_closedBall hx]

theorem clippedChart_outside (p : X) (r : ℝ) {x : X} (hx : 3≤‖x‖) :
    clippedChart p r x=p := by
  have z := chartBump.zero_of_le_dist (x:=x) (by simpa [chartBump,dist_zero_right] using hx)
  simp [clippedChart,z]

theorem clippedChart_mem (p : X) {r : ℝ} (hr : 0<r) (x : X) : clippedChart p r x∈closedBall p (3*r) := by
  by_cases large : 3≤‖x‖
  · rw [clippedChart_outside _ _ large]
    exact mem_closedBall_self (by positivity)
  rw [mem_closedBall,dist_eq_norm,clippedChart,add_sub_cancel_left,norm_smul,norm_smul,
    Real.norm_of_nonneg hr.le,Real.norm_of_nonneg chartBump.nonneg]
  calc
    _ ≤ r*‖x‖ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) chartBump.le_one
    _ ≤ 3*r := (mul_le_mul_of_nonneg_left (le_of_not_ge large) hr.le).trans_eq (mul_comm _ _)

theorem clipped_chart_jets (p : X) {r R : ℝ} (hr : 0<r) (small : 3*r<R) {f : X → ℝ}
    (sm : ContDiffOn ℝ 2 f (ball p R)) {α : ℝ≥0} (h1 : α≤1)
    (hold : ∀ x∈ball p R, HolderNear (α:ℝ) (fderiv ℝ (fderiv ℝ f)) x) :
    let u (x : X) := f (clippedChart p r x)-f p
    ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ ∀ x, HolderNear (α:ℝ) (fderiv ℝ (fderiv ℝ u)) x := by
  intro u
  let T := clippedChart p r
  have st := clippedChart_smooth p r
  have inside (x : X) : T x∈ball p R := closedBall_subset_ball small (clippedChart_mem p hr x)
  have fs x : ContDiffAt ℝ 2 f (T x) := (sm (T x) (inside x)).contDiffAt (isOpen_ball.mem_nhds (inside x))
  have cs : ContDiff ℝ 2 (f ∘ T) := contDiff_iff_contDiffAt.mpr (fun x => (fs x).comp x (st.contDiffAt.of_le (by norm_num)))
  have co : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) 3)
    intro x hx
    contrapose! hx
    have big : 3≤‖x‖ := le_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
    change ¬ f (clippedChart p r x)-f p≠0
    simp [clippedChart_outside p r big]
  refine ⟨cs.sub contDiff_const,co,fun x => ?_⟩
  have ht := holder_hessian_comp α.coe_nonneg (show (α:ℝ)≤1 from h1)
    (st.contDiffAt.of_le (show (3:WithTop ℕ∞)≤∞ by simp)) (fs x) (hold _ (inside x))
  have de : fderiv ℝ u=fderiv ℝ (f ∘ T) := by
    funext y
    change fderiv ℝ (fun x => (f ∘ T) x-f p) y=_
    rw [fderiv_fun_sub (cs.differentiable (by norm_num) y) (differentiableAt_const (f p))]
    rw [(hasFDerivAt_const (f p) y).fderiv,sub_zero]
  rwa [de]

end Ricci5.Analysis
