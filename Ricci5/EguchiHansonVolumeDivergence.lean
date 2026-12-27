import Ricci5.EguchiHansonVolumeFrame

/-! Divergence of the four vector densities. Polar and fibre
derivatives cancel for the two rotating horizontal directions. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

def vary (x : Space4) (p : Fin 4) (t : ℝ) : Space4 := fun k => if k=p then t else x k

theorem vary_self (x : Space4) (p : Fin 4) : vary x p (x p)=x := by
  funext k
  by_cases e : k=p <;> simp [vary,e]

theorem line_deriv {f : Space4 → ℝ} (d : DifferentiableAt ℝ f x) (p : Fin 4) :
    HasDerivAt (fun t => f (vary x p t)) (partialDeriv f p x) (x p) := by
  have h : HasDerivAt (vary x p) (Pi.single p (1 : ℝ)) (x p) := by
    have eq : vary x p=fun t => x+(t-x p) • (Pi.single p (1 : ℝ) : Space4) := by
      funext t k
      by_cases e : k=p
      · subst k; simp [vary]
      · simp [vary,e,Pi.single_apply]
    rw [eq]
    simpa using ((((hasDerivAt_id' (x p)).sub_const (x p)).smul_const
      (Pi.single p (1 : ℝ) : Space4)).const_add x)
  have df : DifferentiableAt ℝ f (vary x p (x p)) := by rwa [vary_self]
  have r := df.hasFDerivAt.comp_hasDerivAt (x p) h
  rw [vary_self] at r
  exact r

set_option maxHeartbeats 1200000 in
theorem density_div (ha : 0<a) (hx : x∈chart a) (i : Fin 4) :
    (∑ p, partialDeriv (fun y => densityFrame a y p i) p x)=
      rho x*∑ j, frameConnection a (x 0) j j i := by
  have d (p) := (line_deriv (density_diff ha hx p i) p).deriv.symm
  have hr := (ha.trans hx.1).ne'
  have hd := (disc_pos ha hx.1).ne'
  have u := ((((hasDerivAt_id' (x 0)).mul (disc_deriv ha hx.1)).mul_const
    (Real.sin (x 1))).div_const 8).deriv
  have b := ((((Real.hasDerivAt_sin (x 1)).const_mul (x 0^2)).mul_const (Real.cos (x 3))).div_const 4).deriv
  have c := ((((Real.hasDerivAt_sin (x 1)).const_mul (x 0^2)).mul_const (Real.sin (x 3))).div_const 4).neg.deriv
  have e := (((Real.hasDerivAt_sin (x 3)).const_mul (x 0^2*Real.cos (x 1))).div_const 4).neg.deriv
  have f := (((Real.hasDerivAt_cos (x 3)).const_mul (x 0^2*Real.cos (x 1))).div_const 4).neg.deriv
  simp only [Pi.mul_apply] at u
  change deriv (fun t => -(x 0^2*Real.sin t*Real.sin (x 3)/4)) (x 1)=_ at c
  change deriv (fun t => -(x 0^2*Real.cos (x 1)*Real.sin t/4)) (x 3)=_ at e
  change deriv (fun t => -(x 0^2*Real.cos (x 1)*Real.cos t/4)) (x 3)=_ at f
  rw [Fin.sum_univ_four,Fin.sum_univ_four,d,d,d,d]
  rw [show frameConnection a (x 0) 0=0 from rfl,
    show frameConnection a (x 0) 1=radialRate a (x 0) • generator 0 from rfl,
    show frameConnection a (x 0) 2=radialRate a (x 0) • generator 1 from rfl,
    show frameConnection a (x 0) 3=longRate a (x 0) • generator 2 from rfl]
  fin_cases i
  · change deriv (fun t => t*discRoot a t*Real.sin (x 1)/8) (x 0)+deriv (fun _ => (0:ℝ)) (x 1)+
      deriv (fun _ => (0:ℝ)) (x 2)+deriv (fun _ => (0:ℝ)) (x 3)=rho x*
      (0+radialRate a (x 0)*1+radialRate a (x 0)*1+longRate a (x 0)*1)
    rw [u]
    simp only [deriv_const,rho,radialRate,longRate,middleRate]
    field_simp [hr,hd]
    <;> ring
  · change deriv (fun _ => (0:ℝ)) (x 0)+
      deriv (fun t => x 0^2*Real.sin t*Real.cos (x 3)/4) (x 1)+
      deriv (fun _ => x 0^2*Real.sin (x 3)/4) (x 2)+
      deriv (fun t => -(x 0^2*Real.cos (x 1)*Real.sin t/4)) (x 3)=_
    rw [b,e]
    simp [generator,quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    <;> ring
  · change deriv (fun _ => (0:ℝ)) (x 0)+
      deriv (fun t => -(x 0^2*Real.sin t*Real.sin (x 3)/4)) (x 1)+
      deriv (fun _ => x 0^2*Real.cos (x 3)/4) (x 2)+
      deriv (fun t => -(x 0^2*Real.cos (x 1)*Real.cos t/4)) (x 3)=_
    rw [c,f]
    simp [generator,quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    <;> ring
  · change deriv (fun _ => (0:ℝ)) (x 0)+deriv (fun _ => (0:ℝ)) (x 1)+
      deriv (fun _ => (0:ℝ)) (x 2)+
      deriv (fun _ => x 0^4*Real.sin (x 1)/(4*discRoot a (x 0))) (x 3)=_
    simp [generator,quaternionMatrix,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    <;> ring

end Ricci5.EguchiHanson.AngularForms.FrameJet
