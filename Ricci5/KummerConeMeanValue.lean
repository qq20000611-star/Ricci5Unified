import Ricci5.KummerSchauderAverages
import Ricci5.KummerConeHodgeKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The four constant Hodge rows have a mean-value property already for
C¹ coefficient fields. Mixed derivatives are interchanged on the smooth
test kernel; no second derivative of the input is used. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace Ricci5.Kummer.FlatCone
open Schauder
local notation "D" => LocalMetric.partialDeriv

private theorem mixed_avg {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) {t : ℝ} (ht : t≠0) (a i : I) :
    avg (psi.d i) (D f a) x t=avg (psi.d a) (D f i) x t := by
  apply mul_left_cancel₀ ht
  rw [ibp_c1 _ hf,ibp_c1 _ hf]
  have eqn : ((psi.d i).d a).val=((psi.d a).d i).val := by funext y; exact psi.toField.d_comm i a y
  simp only [avg,eqn]

private theorem integral_rows (g : E → I → I → ℝ) (hg : Continuous g) (k : Kernel)
    (H : ∀ y : E, ‖y‖≤2 → rows (g y)=0) (l : I) :
    rows (fun i j => ∫ y, k y*g y i j) l=0 := by
  let A (y : E) := k y • g y
  have cont : Continuous A := k.smooth.continuous.smul hg
  have sup : HasCompactSupport A := HasCompactSupport.intro (isCompact_closedBall (0:E) 2) (by
    intro y hy
    have outside : 2<‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    simp [A,k.outside y outside])
  have int := cont.integrable_of_hasCompactSupport sup (μ:=(volume : Measure E))
  have eqn : (∫ y, A y)=(fun i j => ∫ y, k y*g y i j) := by
    funext i j
    let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) j).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => I → ℝ) i)
    exact (L.integral_comp_comm int).symm
  rw [←eqn,←flatRowMap_apply,←(flatRowMap l).integral_comp_comm int]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro y
  by_cases hy : ‖y‖≤2
  · simp only [A,map_smul,flatRowMap_apply,H y hy,Pi.zero_apply,smul_zero]
  · simp [A,k.outside y (lt_of_not_ge hy)]

private theorem scale_derivative_c1 {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) (t : ℝ) :
    HasDerivAt (fun s => avg eta f x s) (-(∑ i, avg (psi.d i) (D f i) x t)) t := by
  have deriv := moving_mean_c1 eta hf (P:=fun _ => x) (V:=id) continuous_const continuous_id t
  have dir (y v : E) : fderiv ℝ f y v=∑ i, v i*D f i y := by
    have e : v=∑ i, v i • (Pi.single i (1:ℝ) : E) := by
      funext j; simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
    conv_lhs => rw [e,map_sum]
    simp only [map_smul,smul_eq_mul]; rfl
  have swap (y : E) : eta y*fderiv ℝ f (x+t • y) y= -(∑ i, (psi.d i) y*D f i (x+t • y)) := by
    rw [dir,Finset.mul_sum,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [d_psi]; ring
  have ok (i : I) : Continuous (D f i) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have integ (i : I) := avg_integrable_of_continuous (psi.d i) (ok i) x t
  change HasDerivAt (fun s => avg eta f x s) (∫ y, eta y*fderiv ℝ f (x+t • y) y) t at deriv
  simpa only [swap,integral_neg,integral_finset_sum _ (fun i _ => integ i),avg] using deriv

theorem mean_value_c1 {u : I → E → ℝ} (hu : ∀ j, ContDiff ℝ 1 (u j)) (x : E) {r : ℝ} (hr : 0<r)
    (he : ∀ t∈Ioo (0:ℝ) r, ∀ y : E, ‖y‖≤2 → rows (fun i j => D (u j) i (x+t • y))=0) (j : I) :
    avg eta (u j) x r=massEta*u j x := by
  let F (t : ℝ) := avg eta (u j) x t
  have hd (t : ℝ) := scale_derivative_c1 (hu j) x t
  have zero (t : ℝ) (ht : t∈Ioo (0:ℝ) r) : deriv F t=0 := by
    let H (a i k : I) := avg (psi.d a) (D (u k) i) x t
    have sym (a i k : I) : H i a k=H a i k := mixed_avg (hu k) x ht.1.ne' a i
    have eqn (a l : I) : rows (H a) l=0 := by
      apply integral_rows (fun y i k => D (u k) i (x+t • y)) _ (psi.d a) (he t ht) l
      apply continuous_pi; intro i; apply continuous_pi; intro k
      exact (((hu k).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
        (continuous_const.fun_add (continuous_id.const_smul t))
    have sum := trace_zero_of_rows sym eqn j
    rw [show deriv F t= -(∑ i, H i i j) from (hd t).deriv,sum,neg_zero]
  have cont : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have diff : DifferentiableOn ℝ F (Ioo (0:ℝ) r) := fun t _ => (hd t).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,slope⟩ := exists_deriv_eq_slope F hr cont.continuousOn diff
  rw [zero t ht,sub_zero] at slope
  have eqn := (div_eq_zero_iff.mp slope.symm).resolve_right hr.ne'
  exact (sub_eq_zero.mp eqn).trans (avg_zero _ _)

end Ricci5.Kummer.FlatCone
