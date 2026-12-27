import Ricci5.EguchiHansonStaticKernel

/-! Trace conditions are imposed once on the uncut flux. The support
of the canonical cutoff removes the outer face automatically. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open scoped Quaternion RealInnerProductSpace
open Ricci5.Kummer.Radial
variable {a : ℝ} {H : Field}

structure RawTraces (a : ℝ) (V : VField) : Prop where
  near : ∀ z∈OpenAngles, ∃ C : ℝ,
    ∀ᶠ r in 𝓝[>] a, |V (coords (r,z)) 0|≤C
  polar : ∀ r∈Ioi a, ∀ p∈Az, ∀ q∈Az,
    ContinuousOn (fun t => angularField V r t p q) (Icc 0 Real.pi)
  phi : ∀ r∈Ioi a, ∀ t∈Polar, ∀ q∈Az,
    ContinuousOn (fun p => angularField V r t p q) (Icc 0 (2*Real.pi)) ∧
    angularField V r t (2*Real.pi) q=angularField V r t 0 q
  psi : ∀ r∈Ioi a, ∀ t∈Polar, ∀ p∈Az,
    ContinuousOn (fun q => angularField V r t p q) (Icc 0 (2*Real.pi)) ∧
    angularField V r t p (2*Real.pi)=angularField V r t p 0

theorem cut_bounds (n : ℕ) (r : ℝ) : 0≤cut2 n r ∧ cut2 n r≤1 := by
  unfold cut2
  exact ⟨sq_nonneg _,pow_le_one₀ (cutoff_nonneg _) (cutoff_le_one _)⟩

theorem RawTraces.cut (h : RawTraces a (rawFlux a H)) (n : ℕ) : EulerTraces a (testFlux a H n) := by
  have g (r t p q) : angularField (testFlux a H n) r t p q=
      cut2 n r • angularField (rawFlux a H) r t p q :=
    test_flux_value a H n (coords (r,t,p,q))
  refine ⟨?_,fun z _ => far_trace a H n z,?_,?_,?_⟩
  · intro z hz
    obtain ⟨C,b⟩ := h.near z hz
    refine ⟨C,?_⟩
    filter_upwards [b] with r hr
    obtain ⟨pos,le⟩ := cut_bounds n r
    rw [test_flux_value,Pi.smul_apply,smul_eq_mul,show coords (r,z) 0=r from rfl,abs_mul,abs_of_nonneg pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) le).trans hr
  · intro r hr p hp q hq
    simp_rw [g]
    exact (continuousOn_const (c:=cut2 n r)).smul (h.polar r hr p hp q hq)
  · intro r hr t ht q hq
    obtain ⟨d,e⟩ := h.phi r hr t ht q hq
    simp_rw [g]
    exact ⟨(continuousOn_const (c:=cut2 n r)).smul d,congrArg (fun v : Space4 => cut2 n r • v) e⟩
  · intro r hr t ht p hp
    obtain ⟨d,e⟩ := h.psi r hr t ht p hp
    simp_rw [g]
    exact ⟨(continuousOn_const (c:=cut2 n r)).smul d,congrArg (fun v : Space4 => cut2 n r • v) e⟩

theorem asQ_cont : Continuous asQ := by
  let L : Space4 →ₗ[ℝ] ℍ :=
    { toFun := asQ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact L.continuous_of_finiteDimensional

theorem end_measurable (ha : 0<a) {f : EulerShell → ℍ} (c : ContinuousOn f (regularBox a)) :
    AEStronglyMeasurable f (metricEndVolume a a) := by
  rw [box_eq ha]
  exact (c.aestronglyMeasurable (μ:=volume) (open_box a).measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem divergence_measurable (ha : 0<a) (h : ∀ y∈regularBox a, C2 H (coords y)) :
    AEStronglyMeasurable (divergenceForm a H) (metricEndVolume a a) := by
  apply end_measurable ha
  intro y m
  have d := differentiableAt_pi.mpr (delta_diff ha (coords_chart m) (h y m))
  exact (asQ_cont.continuousAt.comp (d.continuousAt.comp coords_cont.continuousAt)).continuousWithinAt

theorem symbol_measurable (ha : 0<a) (h : ∀ y∈regularBox a, C2 H (coords y)) :
    AEStronglyMeasurable (radialTerm a H) (metricEndVolume a a) := by
  apply end_measurable ha
  intro y m
  have d : ContinuousAt (radialSymbol a H) (coords y) := by
    have r := (ha.trans m.1).ne'
    have s := (disc_pos ha m.1).ne'
    have dl : ContinuousAt (fun z : Space4 => (radialLength a (z 0))⁻¹) (coords y) := by
      have hr : coords y 0≠0 := r
      have hs : discRoot a (coords y 0)≠0 := s
      simp only [radialLength,inv_div]
      unfold discRoot
      fun_prop (disch:=positivity)
    exact continuousAt_pi.mpr (fun k => dl.mul ((FD_of_C2 (h y m) k 0).continuousAt))
  exact (asQ_cont.continuousAt.comp (d.comp coords_cont.continuousAt)).continuousWithinAt

end Ricci5.EguchiHanson.AngularForms.FrameJet
