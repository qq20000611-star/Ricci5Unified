import Ricci5.EguchiHansonCurvatureForms

/-! The full Riemann curvature in the adapted frame and the vanishing of
every Ricci component on the entire regular Eguchi--Hanson Euler chart. -/
noncomputable section
open Filter Matrix Set Function Topology
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric PeriodForm

private def EMat (a : ℝ) (y : Space4) : Mat4 := Matrix.of (adaptedForm a y)
private def WMat (a : ℝ) := quaternionConnection (rateForm a)

private theorem WMat_eq (a : ℝ) (y : Space4) (i b k : Fin 4) :
    WMat a i y b k=connectionForms a y b k i := by
  fin_cases b <;> fin_cases k <;> rfl

private theorem adapted_smooth2 {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (b j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => EMat a y b j) x := by
  have dr := (disc_pos ha hr).ne'
  have nz := (ha.trans hr).ne'
  have nd := (sub_pos.mpr (pow_lt_pow_left₀ hr ha.le (by decide : (4:ℕ)≠0))).ne'
  have root : ContDiffAt ℝ 2 (fun y : Space4 => discRoot a (y 0)) x := by
    unfold discRoot
    fun_prop (disch := assumption)
  change ContDiffAt ℝ 2 (fun y => adaptedForm a y b j) x
  refine Fin.cases ?_ (fun n => ?_) b
  · simp only [adaptedForm_zero,radialLength]
    exact (((contDiffAt_apply ℝ ℝ 0 x).pow 2).div root dr).mul contDiffAt_const
  · simp only [adaptedForm_succ,angularLength]
    have l := (link_smooth n j).contDiffAt (x:=x) |>.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
    split_ifs
    · exact (root.div (contDiffAt_const.mul (contDiffAt_apply ℝ ℝ 0 x)) (mul_ne_zero (by norm_num) nz)).mul l
    · exact ((contDiffAt_apply ℝ ℝ 0 x).div_const 2).mul l

private theorem WMat_diff {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (i b k : Fin 4) :
    DifferentiableAt ℝ (fun y => WMat a i y b k) x := by
  have dA (n : Fin 3) : DifferentiableAt ℝ (fun y => rateForm a n y i) x := by
    have d : DifferentiableAt ℝ (rate a n ∘ (fun y : Space4 => y 0)) x :=
      DifferentiableAt.comp (g:=rate a n) (f:=fun y : Space4 => y 0) x
        (rate_derivative ha hr n).differentiableAt (differentiableAt_apply (𝕜:=ℝ) (0 : Fin 4) x)
    exact d.mul (adapted_differentiable ha hr n.succ i)
  fin_cases b <;> fin_cases k <;>
    simp only [WMat,quaternionConnection,quaternionMatrix,Matrix.of_apply] <;>
    first | exact differentiableAt_const _ | exact dA _ | exact (dA _).neg

theorem riemann_in_adapted_frame {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (i j : Fin 4) :
    (Matrix.of (adaptedForm a x))*connectionCurvatureMatrix (gammaMatrix (metric a)) x i j=
      quaternionMatrix (fun n => eigenvalue a n (x 0)*positiveTwo a x n i j)*(Matrix.of (adaptedForm a x)) := by
  have hg : RegularAt (metric a) x := by
    refine ⟨?_,metric_entry_smooth ha hx⟩
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    exact metric_posDef ha hy
  have con (p : Fin 4) : ∀ᶠ y in 𝓝 x, EMat a y*gammaMatrix (metric a) p y=
      matPartial (EMat a) p y+WMat a p y*EMat a y := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    funext b k
    simp only [Matrix.mul_apply,EMat,gammaMatrix,matPartial,Matrix.add_apply,Matrix.of_apply,WMat_eq]
    exact adapted_christoffel ha hy b p k
  have h := curvature_of_coframe (adapted_smooth2 ha hx.1) (fun p b k => gamma_diff hg b p k)
    (WMat_diff ha hx.1) con i j
  rw [show connectionCurvatureMatrix (WMat a) x i j=_ from curvature_form_matrix ha hx.1 i j] at h
  exact h

def plusPair (n : Fin 3) (u v : Space4) : ℝ :=
  u 0*v n.succ-u n.succ*v 0+u (next n).succ*v (next (next n)).succ-u (next (next n)).succ*v (next n).succ

def generator (n : Fin 3) : Mat4 :=
  quaternionMatrix (fun j => if j=n then 1 else 0)

theorem generator_square (n : Fin 3) : generator n*generator n= -(1:Mat4) := by
  funext i j
  fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,generator,quaternionMatrix,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

theorem quaternion_sum (q : Fin 3 → ℝ) :
    quaternionMatrix q=∑ n, q n • generator n := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator,quaternionMatrix,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons]

theorem plusPair_dot (n : Fin 3) (u v : Space4) :
    plusPair n u v=v ⬝ᵥ (generator n*ᵥu) := by
  fin_cases n <;> simp [plusPair,next,generator,quaternionMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

private def frameTraceMap (rates : Fin 3 → ℝ) (v w : Space4) : Mat4 :=
  ∑ n, rates n • Matrix.vecMulVec (generator n*ᵥw) (v ᵥ* generator n)

private theorem outer_apply (a b u : Space4) (s : Fin 4) :
    (Matrix.vecMulVec a b*ᵥu) s=a s*(b ⬝ᵥ u) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,Finset.mul_sum,mul_assoc]

private theorem frameTraceMap_apply (rates : Fin 3 → ℝ) (u v w : Space4) (s : Fin 4) :
    (frameTraceMap rates v w*ᵥu) s=(quaternionMatrix (fun n => rates n*plusPair n u v)*ᵥw) s := by
  rw [quaternion_sum]
  simp only [frameTraceMap,Fin.sum_univ_three,Matrix.add_mulVec,Matrix.smul_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,outer_apply,plusPair_dot,Matrix.dotProduct_mulVec]
  ring

private theorem frameTraceMap_trace (rates : Fin 3 → ℝ) (v w : Space4) :
    (frameTraceMap rates v w).trace= -(rates 0+rates 1+rates 2)*(v ⬝ᵥ w) := by
  have each (n : Fin 3) : (generator n*ᵥw) ⬝ᵥ (v ᵥ* generator n)= -(v ⬝ᵥ w) := by
    rw [dotProduct_comm,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,generator_square]
    rw [Matrix.neg_mulVec,Matrix.one_mulVec,dotProduct_neg]
  simp only [frameTraceMap,Fin.sum_univ_three,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_vecMulVec,each,smul_eq_mul]
  ring

/-- In coordinate indices this is the Ricci contraction Rⁱₖᵢⱼ. -/
theorem ricci_flat_euler {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (k j : Fin 4) :
    (∑ i,riemann (metric a) x i k i j)=0 := by
  let E := EMat a x
  let col (p : Fin 4) := fun b => E b p
  let rates := fun n => eigenvalue a n (x 0)
  let A : Mat4 := Matrix.of fun l i => riemann (metric a) x l k i j
  let B := frameTraceMap rates (col j) (col k)
  have contract : E*A=B*E := by
    funext b i
    have e := congrArg (fun M : Mat4 => M b k) (riemann_in_adapted_frame ha hx i j)
    have p (n) : positiveTwo a x n i j=plusPair n (col i) (col j) := by
      unfold positiveTwo plusPair wedge col E EMat
      simp only [Matrix.of_apply]; ring
    change (∑ l,E b l*riemann (metric a) x l k i j)=(B*ᵥcol i) b
    rw [show (B*ᵥcol i) b=_ from frameTraceMap_apply rates (col i) (col j) (col k) b]
    simpa only [Matrix.mul_apply,connectionCurvatureMatrix_gamma,p,E,EMat,rates,Matrix.mulVec,dotProduct,col] using e
  have detG := (metric_posDef ha hx).det_pos.ne'
  rw [adapted_metric ha hx,Matrix.det_mul,Matrix.det_transpose] at detG
  have invert : IsUnit E.det := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp detG).1
  have Aeq : A=E⁻¹*(B*E) := by
    rw [←contract,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ invert,Matrix.one_mul]
  change A.trace=0
  rw [Aeq,Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ invert,Matrix.mul_one]
  rw [show B.trace=_ from frameTraceMap_trace rates (col j) (col k)]
  have sum_zero : rates 0+rates 1+rates 2=0 := by simp [rates,eigenvalue]; ring
  rw [sum_zero,neg_zero,zero_mul]

end Ricci5.EguchiHanson.AngularForms
