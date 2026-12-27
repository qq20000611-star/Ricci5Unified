import Ricci5.KummerRadialHodgeInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The radial compatibility condition, its obstruction for an unbalanced
Kummer volume defect, and a compactly supported solution obtained with
one prescribed compensating profile at a larger squared radius. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Annular Radial

/-- Given a continuous radial flux derivative, vanishing of its integral
is exactly the compatibility condition for zero flux at both ends. -/
theorem zero_flux_iff {l r : ℝ} {h : ℝ → ℝ} (hc : Continuous h) :
    (∃ J : ℝ → ℝ, J l=0 ∧ J r=0 ∧ ∀ x∈uIcc l r, HasDerivAt J (h x) x) ↔
      (∫ x in l..r, h x)=0 := by
  constructor
  · rintro ⟨J,hl,hr,hJ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hJ (hc.intervalIntegrable l r),hl,hr,sub_self]
  · intro hz
    refine ⟨fun y => ∫ x in l..y, h x, by simp, hz, fun x _ => ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem cutoff_scaled (S x : ℝ) :
    HasDerivAt (fun t : ℝ => cutoff (t/S)) (deriv cutoff (x/S)/S) x := by
  convert ((cutoff_smooth.differentiable (by simp) (x/S)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const S)) using 1
  · funext z; simp [Function.comp_def,div_eq_mul_inv]
  · simp [div_eq_mul_inv]

/-- This is twice the radial volume density times the normalized defect
(density - 1) / density. -/
def defectFluxDerivative (a S x : ℝ) := a^4*(deriv cutoff (x/S)/S)

theorem defect_weight {a S x : ℝ} (hS : 0<S) (hx : 0<x) :
    defectFluxDerivative a S x=2*x*(density a S x-1) := by
  unfold defectFluxDerivative density
  field_simp [hS.ne',hx.ne']
  ring

theorem no_unbalanced_radial_flux {a S : ℝ} (ha : 0<a) (hS : 0<S) :
    ¬ ∃ J : ℝ → ℝ, J S=0 ∧ J (2*S)=0 ∧
      ∀ x∈uIcc S (2*S), HasDerivAt J (defectFluxDerivative a S x) x := by
  rintro ⟨J,h₁,h₂,hd⟩
  let G (x:ℝ) := a^4*cutoff (x/S)
  have derivG (x:ℝ) : HasDerivAt G (defectFluxDerivative a S x) x :=
    (cutoff_scaled S x).const_mul _
  have hc : Continuous (defectFluxDerivative a S) := continuous_const.mul
    (((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_id.div_const S)).div_const S)
  have e := (zero_flux_iff hc).mp ⟨J,h₁,h₂,hd⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivG x)
    (hc.intervalIntegrable _ _)] at e
  simp [G,mul_div_cancel_right₀ _ hS.ne',div_self hS.ne',cutoff_outer le_rfl,
    cutoff_inner le_rfl,ha.ne'] at e

def balancedFlux (a S B x : ℝ) := a^4*(cutoff (x/S)-cutoff (x/B))

def balancedSource (a S B x : ℝ) :=
  (defectFluxDerivative a S x-defectFluxDerivative a B x)/(2*x*density a S x)

theorem balancedFlux_derivative (a S B x : ℝ) : HasDerivAt (balancedFlux a S B)
    (defectFluxDerivative a S x-defectFluxDerivative a B x) x := by
  convert ((cutoff_scaled S x).sub (cutoff_scaled B x)).const_mul (a^4) using 1
  · funext z; simp [balancedFlux]
  · dsimp [defectFluxDerivative]; ring

theorem balanced_rows {a S B : ℝ} (hS : 0<S) {p : C2} (hx : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) :
    hodgeRows (physicalInverse a S p) (fderiv ℝ (solution a S (balancedFlux a S B)) p)=
      (0,(balancedSource a S B (flatNorm p):ℂ)) :=
  physical_rows hS hx hD (balancedFlux_derivative a S B _)

theorem balancedSource_inner_shell {a S B x : ℝ} (hS : 0<S) (hB : 0<B) (hx : 0<x) (hb : x<B) :
    balancedSource a S B x=(density a S x-1)/density a S x := by
  rw [balancedSource,defect_weight hS hx]
  simp only [defectFluxDerivative,deriv_cutoff_inner ((div_lt_one hB).mpr hb),zero_div,mul_zero,sub_zero]
  by_cases hd : density a S x=0
  · simp [hd]
  field_simp [hx.ne',hd]

theorem balancedSource_compensator {a S B x : ℝ} (hS : 0<S) (hs : 2*S<x) :
    balancedSource a S B x= -(defectFluxDerivative a B x)/(2*x) := by
  have hx : 0<x := by linarith
  rw [balancedSource,defect_weight hS hx,(outer_model a hS hs).2]
  simp

theorem flux_core {a S B x : ℝ} (hS : 0<S) (hSB : S≤B) (hx : x≤S) :
    balancedFlux a S B x=0 := by
  simp [balancedFlux,cutoff_inner ((div_le_one hS).mpr hx),
    cutoff_inner ((div_le_one (hS.trans_le hSB)).mpr (hx.trans hSB))]

theorem flux_exterior {a S B x : ℝ} (hS : 0<S) (hSB : S≤B) (hx : 2*B≤x) :
    balancedFlux a S B x=0 := by
  simp [balancedFlux,cutoff_outer ((le_div_iff₀ hS).mpr (by linarith)),
    cutoff_outer ((le_div_iff₀ (hS.trans_le hSB)).mpr hx)]

theorem monopole_between_shells {a S B x : ℝ} (hS : 0<S) (hB : 0<B) (hs : 2*S<x) (hb : x≤B) :
    slope a S (balancedFlux a S B) x= -(a^4)/x^2 := by
  rw [slope,balancedFlux,cutoff_outer ((le_div_iff₀ hS).mpr hs.le),
    cutoff_inner ((div_le_one hB).mpr hb),(outer_model a hS hs).1]
  ring

theorem slope_smooth_of_flux {a S : ℝ} {J : ℝ → ℝ} (hS : 0<S)
    (hj : ContDiff ℝ (⊤ : ℕ∞) J) (hzero : ∀ x≤S, J x=0) :
    ContDiff ℝ (⊤ : ℕ∞) (slope a S J) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hi : x<S
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hi] with y hy
    simp [slope,hzero y hy.le]
  have hx : 0<x := hS.trans_le (le_of_not_gt hi)
  have q : ContDiffAt ℝ (⊤ : ℕ∞) (momentum a S) x := by
    apply ContDiffAt.sqrt
    · exact (contDiffAt_id.pow 2).add (contDiffAt_const.mul (cutoff_smooth.contDiffAt.comp x
        (contDiffAt_id.div_const S)))
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx)
        (mul_nonneg (by positivity : 0≤a^4) (cutoff_nonneg _))).ne'
  exact hj.contDiffAt.div (contDiffAt_id.mul q) (mul_ne_zero hx.ne' (momentum_pos a S hx).ne')

theorem balancedFlux_smooth (a S B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (balancedFlux a S B) :=
  contDiff_const.mul ((cutoff_smooth.comp (contDiff_id.div_const S)).sub
    (cutoff_smooth.comp (contDiff_id.div_const B)))

theorem slope_smooth {a S B : ℝ} (hS : 0<S) (hSB : S≤B) :
    ContDiff ℝ (⊤ : ℕ∞) (slope a S (balancedFlux a S B)) :=
  slope_smooth_of_flux hS (balancedFlux_smooth a S B) (fun _ => flux_core hS hSB)

theorem solution_odd (a S : ℝ) (J : ℝ → ℝ) (p : C2) : solution a S J (-p) = -solution a S J p := by
  simp [solution,field,flatNorm]

theorem solution_support {a S B : ℝ} (hS : 0<S) (hSB : S≤B) (p : C2)
    (h : flatNorm p≤S ∨ 2*B≤flatNorm p) : solution a S (balancedFlux a S B) p=0 := by
  rcases h with hi|ho
  · simp [solution,field,slope,flux_core hS hSB hi]
  · simp [solution,field,slope,flux_exterior hS hSB ho]

theorem balancedSolution_smooth {a S B : ℝ} (hS : 0<S) (hSB : S≤B) :
    ContDiff ℝ (⊤ : ℕ∞) (solution a S (balancedFlux a S B)) := by
  have hf := Complex.ofRealCLM.contDiff.comp ((slope_smooth (a:=a) hS hSB).comp flatNorm_smooth)
  exact (hf.mul (Complex.conjCLE.contDiff.comp contDiff_fst)).prodMk
    (hf.mul (Complex.conjCLE.contDiff.comp contDiff_snd))

end Ricci5.Kummer.RadialHodge
