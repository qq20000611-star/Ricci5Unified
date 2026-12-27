import Ricci5.EguchiHansonFrameDivergence

/-! Metric volume times the inverse coframe, in Euler coordinates.
There are no inverse polar sines in these four vector densities. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

def rho (x : Space4) := x 0^3*Real.sin (x 1)/8

theorem rho_metric (ha : 0<a) (hx : x∈chart a) :
    Real.sqrt (metric a x).det=rho x := volume_density ha x hx.1 (Ioo_subset_Icc_self hx.2)

def densityFrame (a : ℝ) (x : Space4) : Mat4 :=
  let r := x 0
  let s := Real.sin (x 1)
  let c := Real.cos (x 1)
  let u := Real.cos (x 3)
  let v := Real.sin (x 3)
  let D := discRoot a r
  !![r*D*s/8,0,0,0;
     0,r^2*s*u/4,-(r^2*s*v/4),0;
     0,r^2*v/4,r^2*u/4,0;
     0,-(r^2*c*v/4),-(r^2*c*u/4),r^4*s/(4*D)]

private theorem co_explicit (a : ℝ) (x : Space4) :
    co a x=!![radialLength a (x 0),0,0,0;
      0,x 0/2*Real.cos (x 3),x 0/2*(Real.sin (x 3)*Real.sin (x 1)),0;
      0,x 0/2*(-Real.sin (x 3)),x 0/2*(Real.cos (x 3)*Real.sin (x 1)),0;
      0,0,discRoot a (x 0)/(2*x 0)*Real.cos (x 1),discRoot a (x 0)/(2*x 0)] := by
  funext i j
  refine Fin.cases ?_ (fun n => ?_) i
  · change radialLength a (x 0)*dx 0 j=_
    fin_cases j <;> simp (config:={decide:=true}) [dx,Pi.single_apply]
  · change angularLength a (x 0) n*link x n j=_
    fin_cases n <;> fin_cases j <;> simp (config:={decide:=true}) [dx,Pi.single_apply,angularLength,link,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

set_option maxHeartbeats 1000000 in
theorem density_inverse (ha : 0<a) (hx : x∈chart a) :
    co a x*densityFrame a x=rho x • (1:Mat4) := by
  have hr := (ha.trans hx.1).ne'
  have hd := (disc_pos ha hx.1).ne'
  have cs : Real.cos (x 3)^2=1-Real.sin (x 3)^2 := by linarith [Real.sin_sq_add_cos_sq (x 3)]
  rw [co_explicit]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp (config:={decide:=true}) [densityFrame,Matrix.mul_apply,Fin.sum_univ_four,rho,
      radialLength,Matrix.one_apply,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
    field_simp [hr,hd] <;> ring_nf <;> (try simp only [cs]) <;> ring

theorem density_direction (ha : 0<a) (hx : x∈chart a) (p i : Fin 4) :
    densityFrame a x p i=rho x*frameDirection a x i p := by
  have e : densityFrame a x=rho x • (co a x)⁻¹ := by
    have u := congrArg (fun B : Mat4 => (co a x)⁻¹*B) (density_inverse ha hx)
    simpa only [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (invert ha hx),Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one] using u
  rw [e]
  simp only [Matrix.smul_apply,smul_eq_mul,frameDirection,Matrix.mulVec_single_one]
  <;> rfl

theorem rho_diff (x : Space4) : DifferentiableAt ℝ rho x := by
  unfold rho
  fun_prop

theorem density_diff (ha : 0<a) (hx : x∈chart a) (p i : Fin 4) :
    DifferentiableAt ℝ (fun y => densityFrame a y p i) x := by
  have d := (rho_diff x).mul (differentiableAt_pi.mp (direction_diff ha hx i) p)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
  exact density_direction ha hy p i

end Ricci5.EguchiHanson.AngularForms.FrameJet
