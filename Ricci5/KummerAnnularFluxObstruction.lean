import Ricci5.KummerBalancedVolumeDefect
import Ricci5.KummerSmoothHodgeRows
import Ricci5.KummerDensityDefect
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A compactly supported angularly dependent correction cannot remove
the unbalanced radial determinant defect either. The obstruction is
obtained by integration of the physical flux in the flat lift. -/
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric Radial Annular Wirtinger ChartCompactness Concentration

local notation "ν₄" => (Measure.addHaar : Measure C2)

theorem cutoff_antitone : Antitone cutoff := by
  intro x y h
  exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right h 1)) 1

private theorem integrable_dir {g : C2 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : C2) :
    Integrable (fun x => fderiv ℝ g x v) ν₄ :=
  ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

private theorem integral_dir_zero {g : C2 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : C2) :
    (∫ x, fderiv ℝ g x v ∂ν₄)=0 := by
  have ed := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=ν₄)
    (f:=fun _ => (1:ℂ)) (g:=g) (v:=v) (by simp)
    (by simpa using integrable_dir hg hc v) (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hg.differentiable (by simp) x)
  simpa using ed

theorem integrable_bar {g : C2 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i : Fin 2) :
    Integrable (bar i g) ν₄ :=
  ((integrable_dir hg hc (axis i)).add ((integrable_dir hg hc (Complex.I • axis i)).const_mul Complex.I)).const_mul _

theorem integral_bar_zero {g : C2 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i : Fin 2) :
    (∫ p, bar i g p ∂ν₄)=0 := by
  simp only [bar,integral_const_mul, integral_add (integrable_dir hg hc (axis i))
      ((integrable_dir hg hc (Complex.I • axis i)).const_mul Complex.I),
    integral_dir_zero hg hc,mul_zero,add_zero]

private theorem bar_cont {g : C2 → ℂ} (hg : ContDiff ℝ 1 g) (i : Fin 2) : Continuous (bar i g) :=
  continuous_const.mul (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)))

theorem nonpos_compact_flux_zero {q : Fin 2 → C2 → ℂ}
    (hq : ∀ i, ContDiff ℝ 1 (q i)) (hc : ∀ i, HasCompactSupport (q i))
    (hs : ∀ p, (∑ i, bar i (q i) p).re≤0) : ∀ p, (∑ i, bar i (q i) p).re=0 := by
  let f (p:C2) := bar 0 (q 0) p+bar 1 (q 1) p
  have cf : Continuous f := (bar_cont (hq 0) 0).add (bar_cont (hq 1) 1)
  have a := integrable_bar (hq 0) (hc 0) 0
  have b := integrable_bar (hq 1) (hc 1) 1
  have fi : Integrable f ν₄ := a.add b
  have z : (∫ p, f p ∂ν₄)=0 := by
    simp [f,integral_add a b,integral_bar_zero (hq _) (hc _)]
  have ez : (∫ p, -(f p).re ∂ν₄)=0 := by
    rw [integral_neg,show (∫ p, (f p).re ∂ν₄)=(∫ p, f p ∂ν₄).re from integral_re fi,z]
    simp
  have nn (p:C2) : 0≤ -(f p).re := neg_nonneg.mpr (by simpa [f,Fin.sum_univ_two] using hs p)
  have ae := (integral_eq_zero_iff_of_nonneg (μ:=ν₄) nn fi.re.neg).mp ez
  have zz := Measure.eq_of_ae_eq ae (Complex.continuous_re.comp cf).neg continuous_const
  intro p
  have t := congrFun zz p
  change -(f p).re=0 at t
  simpa only [f,Fin.sum_univ_two] using neg_eq_zero.mp t

theorem flux_regular (P : BackgroundScale) {w : C2 → C2}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (h₀ : w =ᶠ[𝓝 0] 0) (j : Fin 2) :
    ContDiff ℝ 1 (flux P.a P.S w j) ∧ HasCompactSupport (flux P.a P.S w j) := by
  have zeroAt (z:C2) (h : w z=0) : flux P.a P.S w j z=0 := by simp [flux,h,component]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_),?_⟩
  · by_cases hz : z=0
    · subst z
      exact contDiffAt_const.congr_of_eventuallyEq (h₀.mono fun x hx => zeroAt x hx)
    have hp := flatNorm_positive hz
    have c (i : Fin 2) : ContDiff ℝ 1 (fun z : C2 => component (w z) i) := by
      fin_cases i; exact hw.fst; exact hw.snd
    change ContDiffAt ℝ 1 (fun t => ∑ i, densityMatrix P.a P.S t i j*component (w t) i) z
    simpa only [densityMatrix,Fin.sum_univ_two] using
      (((physical_density_matrix_smooth P hp 0 j).of_le (by simp)).mul (c 0).contDiffAt).add
        (((physical_density_matrix_smooth P hp 1 j).of_le (by simp)).mul (c 1).contDiffAt)
  · rw [hasCompactSupport_iff_eventuallyEq] at hc ⊢
    exact hc.mono fun z hz => zeroAt z hz

/-- There is no C¹ correction with compact support away from the vertex
for the raw gauge source, even if its coefficients have angular dependence. -/
theorem no_compact_unbalanced_correction (P : BackgroundScale) :
    ¬ ∃ w : C2 → C2, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ w =ᶠ[𝓝 0] 0 ∧
      ∀ p, 0<flatNorm p →
        (hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ w p)).2.re=
          (density P.a P.S (flatNorm p)-1)/density P.a P.S (flatNorm p) := by
  rintro ⟨w,hw,hc,h₀,hg⟩
  let q := flux P.a P.S w
  have pos {p:C2} (hx : 0<flatNorm p) := density_positive P.hS cutoffDerivativeBound_spec.1
    cutoffDerivativeBound_spec.2 P.small hx
  have eqn (p:C2) (hx : 0<flatNorm p) : (∑ i, bar i (q i) p).re=density P.a P.S (flatNorm p)-1 := by
    have he := congrArg Complex.re (flux_identity (w:=w) P.hS hx (pos hx).ne' (hw.differentiable (by simp) p))
    rw [Complex.re_ofReal_mul, hg p hx] at he
    exact he.trans (by field_simp [(pos hx).ne'])
  have hs (p:C2) : (∑ i, bar i (q i) p).re≤0 := by
    by_cases h : p=0
    · subst p
      have e (i : Fin 2) : q i =ᶠ[𝓝 0] (fun _ => 0) := h₀.mono fun z hz => by
        change flux P.a P.S w i z=0
        change w z=0 at hz
        simp [flux,hz,component]
      have f (i : Fin 2) : bar i (q i) 0=0 := by simp [bar,(e i).fderiv_eq (𝕜:=ℝ)]
      simp [f]
    rw [eqn p (flatNorm_positive h),density,add_sub_cancel_left]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) P.hS.le) (flatNorm_positive h).le)) cutoff_antitone.deriv_nonpos
  have allzero := nonpos_compact_flux_zero (q:=q) (fun i => (flux_regular P hw hc h₀ i).1)
    (fun i => (flux_regular P hw hc h₀ i).2) hs
  obtain ⟨x,hx,drop⟩ := radial_density_drops P.ha P.hS
  have px := P.hS.trans_le hx.1
  let p : C2 := ((Real.sqrt x:ℂ),0)
  have rad : flatNorm p=x := by simp [p,flatNorm,Complex.normSq_ofReal,Real.mul_self_sqrt px.le]
  have atp := eqn p (rad.symm ▸ px)
  rw [allzero,rad] at atp
  linarith

end Ricci5.Kummer.RadialHodge
