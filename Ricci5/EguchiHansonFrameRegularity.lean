import Ricci5.EguchiHansonFrameDirections

/-! Differentiability of the inverse frame, and one derivative of the
covariant derivative of a twice differentiable endomorphism. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

theorem det_diff {E : Field} (d : FD E x) : DifferentiableAt ℝ (fun y => (E y).det) x := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply (differentiableAt_const _).mul
  suffices ∀ s : Finset (Fin 4), DifferentiableAt ℝ (fun y => ∏ i ∈ s, E y (σ i) i) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (d (σ i) i).mul ih

theorem direction_diff (ha : 0<a) (hx : x∈chart a) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => frameDirection a y i) x := by
  have d : FD (co a) x := adapted_differentiable ha hx.1
  have hn := isUnit_iff_ne_zero.mp (invert ha hx)
  apply differentiableAt_pi.mpr
  intro j
  change DifferentiableAt ℝ (fun y => ((co a y)⁻¹ *ᵥ Pi.single i 1) j) x
  simp only [Matrix.mulVec_single_one,Matrix.col,Matrix.inv_def, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  apply ((det_diff d).inv hn).mul
  apply det_diff
  intro k l
  by_cases hk : l=i
  · subst l; simp only [Matrix.updateCol_self]; exact differentiableAt_const _
  · simp only [Matrix.updateCol_ne hk]; exact d l k

theorem frameConnection_diff (ha : 0<a) (hx : x∈chart a) (i : Fin 4) :
    FD (fun y => frameConnection a (y 0) i) x := by
  refine Fin.cases ?_ (fun n => ?_) i
  · exact fun _ _ => differentiableAt_const _
  · intro k l
    have d : DifferentiableAt ℝ (rate a n ∘ (fun y : Space4 => y 0)) x :=
      DifferentiableAt.comp (g:=rate a n) (f:=fun y : Space4 => y 0) x
        (rate_derivative ha hx.1 n).differentiableAt (differentiableAt_apply (𝕜:=ℝ) (0 : Fin 4) x)
    exact d.mul (differentiableAt_const (generator n k l))

theorem nabla_diff (ha : 0<a) (hx : x∈chart a) {H : Field} (h : C2 H x) (i : Fin 4) :
    FD (frameNabla a H i) x := by
  have hd : FD H x := fun k l => (h k l).differentiableAt (by norm_num)
  have c := frameConnection_diff ha hx i
  intro k l
  have e := (((h k l).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (direction_diff ha hx i)
  exact (e.add (matProd_diff c hd k l)).sub (matProd_diff hd c k l)

end Ricci5.EguchiHanson.AngularForms.FrameJet
