import Ricci5.EguchiHansonFibreIntegral

/-! The integral of the radial-fibre component over each fibre disk is
constant on the bolt. We derive constancy without a choice of primitive. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

variable {u b : Family} {t p : ℝ}

private theorem constant_on_interval {f : ℝ → ℝ} {l r : ℝ}
    (cf : ContinuousOn f (Icc 0 l)) (df : ∀ x∈Ioo 0 l, HasDerivAt f 0 x)
    (hr : r∈Icc 0 l) : f r=f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=f) (f':=fun _ => (0:ℝ))
    hr.1 (cf.mono (Icc_subset_Icc le_rfl hr.2))
    (fun x hx => df x ⟨hx.1,hx.2.trans_le hr.2⟩) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using h.symm)

theorem Joint.theta (h : Joint u) (hp : p∈az) (i : Fin 3) :
    ContinuousOn (uncurry (fun t (z : ℝ × ℝ) => u z.1 i (t,p,z.2))) (polar ×ˢ fibre) := by
  apply (h i).comp (f:=fun x : ℝ × ℝ × ℝ => (x.2.1,x.1,p,x.2.2))
  · fun_prop
  · exact fun _ m => ⟨m.2.1,m.1,hp,m.2.2⟩

theorem Joint.phi (h : Joint u) (ht : t∈polar) (i : Fin 3) :
    ContinuousOn (uncurry (fun p (z : ℝ × ℝ) => u z.1 i (t,p,z.2))) (az ×ˢ fibre) := by
  apply (h i).comp (f:=fun x : ℝ × ℝ × ℝ => (x.2.1,t,x.1,x.2.2))
  · fun_prop
  · exact fun _ m => ⟨m.2.1,ht,m.1,m.2.2⟩

theorem Cylinder.avg_constant (h : Cylinder u b) (ends : HorizontalEnds b)
    (ht : t∈polar) (hp : p∈az) : avg u 2 t p=avg u 2 0 0 := by
  have z : (0:ℝ)∈polar := ⟨le_rfl,Real.pi_pos.le⟩
  have cf : IsCompact fibre := isCompact_Icc.prod isCompact_Icc
  trans avg u 2 0 p
  · apply constant_on_interval (f:=fun t => avg u 2 t p)
      (parameter_integral isCompact_Icc cf (h.joint.theta hp 2)) _ ht
    intro r hr
    rw [←h.avg_dx ends (Ioo_subset_Icc_self hr) hp]
    apply parameter_derivative cf (h.joint.theta hp 2) (h.x.theta hp 2) _ hr
    intro y hy a ha
    exact (h.smooth y.1 hy.1).x 2 (a,p,y.2) ⟨Ioo_subset_Icc_self ha,hp,hy.2⟩
  · apply constant_on_interval (f:=fun p => avg u 2 0 p)
      (parameter_integral isCompact_Icc cf (h.joint.phi z 2)) _ hp
    intro r hr
    nth_rw 2 [←h.avg_dy ends z (Ioo_subset_Icc_self hr)]
    apply parameter_derivative cf (h.joint.phi z 2) (h.y.phi z 2) _ hr
    intro y hy a ha
    exact (h.smooth y.1 hy.1).y 2 (0,a,y.2) ⟨z,Ioo_subset_Icc_self ha,hy.2⟩

end Ricci5.EguchiHanson.Link
