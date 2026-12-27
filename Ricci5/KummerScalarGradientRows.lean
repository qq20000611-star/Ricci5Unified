import Ricci5.KummerMongeDivergence
import Ricci5.KummerScalarReconstructionRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the resolved surface the Hodge rows of the actual complex gradient
of a real potential are zero and half the determinant linearization. -/
noncomputable section
open Set Filter Function Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration Wirtinger ChartCompactness RealGeometry Forms RadialHodge

theorem realPotential_smooth {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) :
    ScalarSmooth (fun z => (f z : ℂ)) := by
  intro i x hx
  let F := i.atParam ⟨x,hx⟩
  have hs := Complex.ofRealCLM.contDiff.contDiffAt.comp x (smooth_inCoordinates hf F)
  have eqn := chart_germ F (fun z => (f z : ℂ))
  exact (hs.congr_of_eventuallyEq eqn).contDiffWithinAt

theorem complex_gradient_flux (P : BackgroundScale) (i : ChartIndex) (u : C2 → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p : C2) :
    ((8*(P.chartMatrix i p).determinant:ℝ):ℂ)*
      (Wirtinger.gauge (chartInverse P i) (holGradient (realLift u hu))).val p=
      ((∑ k, fderiv ℝ (realFlux P i u k) p (realAxes k):ℝ):ℂ) := by
  have E := (chart_trace_flux P i (realLift u hu) p).symm
  rw [cofactor_flux (chart_cofactor_closed P i),mul_apply,chartDensity,chart_hessian_det] at E
  unfold realTraceNumerator at E
  simp_rw [second_real] at E
  rw [coordinate_flux_trace P i hu p]
  push_cast
  linear_combination E

private theorem recover_gauge {D ell : ℝ} {z : ℂ} (nonzero : D≠0)
    (h : ((8*D:ℝ):ℂ)*z=((4*ell*D:ℝ):ℂ)) : z=((ell/2:ℝ):ℂ) := by
  apply mul_left_cancel₀ (show (8:ℂ)*D≠0 from mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr nonzero))
  push_cast at h ⊢
  linear_combination h

theorem gradient_rows_eq_monge (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y)
    (ha : y∈F.index.active P.S) :
    let H := chartInverse P F.index
    hodgeRows (fun j l => (H j l).val F.parameter.val)
      (fderiv ℝ (representative (scalarGradient P (fun z => (f z:ℂ))) F.index) F.parameter.val)=
      (0,((mongeLinear P f y/2:ℝ):ℂ)) := by
  let p := F.parameter.val
  let φ := inCoordinates F f
  let D := (P.chartMatrix F.index p).determinant
  have pos : D≠0 := (chart_hessian_det_pos P F.index p).ne'
  have ho : ContDiffOn ℝ (⊤ : ℕ∞) φ F.chart.target :=
    (hf.comp_contMDiffOn (realChart_symm_smooth F)).contDiffOn
  obtain ⟨u,hu,gu⟩ := smooth_germ F.chart.open_target (frame_parameter_mem_target F) ho
  let v := realLift u hu
  let w := scalarGradient P (fun z => (f z:ℂ))
  have gv : chartValue F.index (fun z => (f z:ℂ))=ᶠ[𝓝 p] v.val :=
    (chart_germ F _).trans (gu.mono (fun q hq => congrArg Complex.ofReal hq))
  have germ : representative w F.index=ᶠ[𝓝 p] ChartCompactness.coordinates (holGradient v) := by
    filter_upwards [F.index.domain_open.mem_nhds F.parameter.property,eventually_eventually_nhds.mpr gv] with x hx he
    let q : F.index.domain := ⟨x,hx⟩
    rw [representative_at w F.index q,scalarGradient_coeffs P (realPotential_smooth hf) (F.index.atParam q)]
    change holPart (fderiv ℝ (chartValue F.index (fun z => (f z:ℂ))) x)=_
    change chartValue F.index (fun z => (f z:ℂ)) =ᶠ[𝓝 x] v.val at he
    rw [he.fderiv_eq,grad_coeff]
  have flux (k : Fin 4) : realFlux P F.index φ k=ᶠ[𝓝 p] realFlux P F.index u k := by
    filter_upwards [gu.fderiv (𝕜:=ℝ)] with x hx
    simp only [realFlux,hx]
  have localEq := local_monge_divergence P hf F ha
  change (∑ k, fderiv ℝ (realFlux P F.index φ k) p (realAxes k))/D=4*mongeLinear P f y at localEq
  have num := (div_eq_iff pos).mp localEq
  change (∑ k, fderiv ℝ (realFlux P F.index φ k) p (realAxes k)) = 4*mongeLinear P f y*D at num
  have dx (k : Fin 4) : fderiv ℝ (realFlux P F.index φ k) p=fderiv ℝ (realFlux P F.index u k) p := (flux k).fderiv_eq
  simp_rw [dx] at num
  have trace := complex_gradient_flux P F.index u hu p
  rw [num] at trace
  dsimp only
  change hodgeRows _ (fderiv ℝ (representative w F.index) p)=_
  have val := recover_gauge (D:=D) (ell:=mongeLinear P f y) (z:=(Wirtinger.gauge (chartInverse P F.index) (holGradient v)).val p) pos trace
  rw [germ.fderiv_eq,hodgeRows_smooth (chartInverse P F.index) (holGradient v) p,gradient_curl,val]
  rfl

end Ricci5.Kummer.Variational
