import Ricci5.KummerMongeTrace
import Ricci5.KummerRealFlux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Equality of the exact Monge--Ampère linearization with normalized
divergence of the metric gradient in a real K3 coordinate window. -/
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm MetricRigidity CapMetric Wirtinger RadialHodge Forms

theorem second_real (u : C2 → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p v w : C2) :
    (dir v (dir w (realLift u hu))).val p=((fderiv ℝ (fderiv ℝ u) p v w:ℝ):ℂ) := by
  have e : (dir w (realLift u hu)).val = fun q => (fderiv ℝ u q w:ℂ) :=
    funext (fun q => dir_realLift u hu q w)
  have h := (hu.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiable (by decide) p
  have d := Complex.ofRealCLM.hasFDerivAt.comp p
    (((ContinuousLinearMap.apply ℝ ℝ) w).hasFDerivAt.comp p h.hasFDerivAt)
  rw [dir_apply,e]
  exact congrArg (fun l : C2 →L[ℝ] ℂ => l v) d.fderiv

theorem coordinate_flux_trace (P : BackgroundScale) (i : ChartIndex) {u : C2 → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p : C2) :
    (∑ k, fderiv ℝ (realFlux P i u k) p (realAxes k)) =
      ∑ k, ∑ l, realGram (adjForm (P.chartMatrix i p)) k l*
        fderiv ℝ (fderiv ℝ u) p (realAxes k) (realAxes l) := by
  have e := congrArg Complex.re (chart_trace_flux P i (realLift u hu) p)
  rw [coordinate_divergence P i u hu p]
  change 8*((barDiv (complexFlux P i u hu)).val p).re=_
  change _=(8*(barDiv (complexFlux P i u hu)).val p).re at e
  unfold realTraceNumerator at e
  simp_rw [second_real] at e
  simpa using e.symm

theorem smooth_germ {u : C2 → ℝ} {O : Set C2} (ho : IsOpen O) {p : C2}
    (hp : p∈O) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u O) :
    ∃ v : C2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ u=ᶠ[𝓝 p] v := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let b : ContDiffBump p := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨fun q => b q*u q,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases inside : x∈O
    · exact b.contDiffAt.mul (hu.contDiffAt (ho.mem_nhds inside))
    have far : b.rOut<dist x p := by
      have hn : ¬dist x p<r := fun h => inside (sub h)
      change r/2<_; linarith
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_const (y:=b.rOut)).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt far] with y hy
    change b y*u y=0
    change b.rOut<dist y p at hy
    rw [b.zero_of_le_dist hy.le,zero_mul]
  · filter_upwards [b.eventuallyEq_one] with q hq
    rw [show b q=1 from hq,one_mul]

theorem local_monge_divergence (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y)
    (ha : y∈F.index.active P.S) :
    (∑ k, fderiv ℝ (realFlux P F.index (inCoordinates F f) k) F.parameter.val (realAxes k))/
        (P.chartMatrix F.index F.parameter).determinant=4*mongeLinear P f y := by
  let p := F.parameter.val
  let u := inCoordinates F f
  have hO : ContDiffOn ℝ (⊤ : ℕ∞) u F.chart.target :=
    (hf.comp_contMDiffOn (realChart_symm_smooth F)).contDiffOn
  obtain ⟨v,hv,germ⟩ := smooth_germ F.chart.open_target (F.value ▸ F.chart.map_source F.in_source) hO
  have hv' := germ.fderiv (𝕜:=ℝ)
  have flux (k : Fin 4) : realFlux P F.index u k=ᶠ[𝓝 p] realFlux P F.index v k := by
    filter_upwards [hv'] with q hq
    simp only [realFlux,hq]
  have dx (k : Fin 4) : fderiv ℝ (realFlux P F.index u k) p=fderiv ℝ (realFlux P F.index v k) p :=
    (flux k).fderiv_eq
  let G := P.chartMatrix F.index p
  have nz : G.determinant≠0 := (chart_hessian_det_pos P F.index p).ne'
  change (∑ k, fderiv ℝ (realFlux P F.index u k) p (realAxes k))/G.determinant=_
  simp_rw [dx]
  rw [coordinate_flux_trace P F.index hv p,mongeLinear_trace P hf F ha]
  change (∑ k, ∑ l, realGram (adjForm G) k l*fderiv ℝ (fderiv ℝ v) p (realAxes k) (realAxes l))/G.determinant=
    ∑ k, ∑ l, (realGram G)⁻¹ k l*fderiv ℝ (fderiv ℝ u) p (oriented k) (oriented l)
  rw [hv'.fderiv_eq,←realGram_inverse G nz]
  have axes (k : Fin 4) : oriented k=realAxes k := by fin_cases k <;> simp [oriented,realAxes,axis,Prod.smul_mk]
  simp only [axes,Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
  field_simp [nz] <;> rfl

end Ricci5.Kummer.RealGeometry
