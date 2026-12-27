import Ricci5.KummerBalancedVolumeDefect
import Ricci5.KummerWedgeEstimates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Radial flux data supplied by a prescribed smooth source. An integral
at the original shell determines the single compensating coefficient.
This applies also to entries of the normalized trace-free wedge matrix. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric Radial

structure SupportedFlux (S B : ℝ) where
  val : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) val
  core : ∀ x≤S, val x=0
  exterior : ∀ x, 2*B≤x → val x=0

def explicitFlux (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) : SupportedFlux P.S B where
  val := balancedFlux P.a P.S B
  smooth := balancedFlux_smooth _ _ _
  core := fun _ => flux_core P.hS hSB
  exterior := fun _ => flux_exterior P.hS hSB

def sourceMoment (P : BackgroundScale) (g : ℝ → ℝ) :=
  ∫ x in P.S..(2*P.S), 2*x*density P.a P.S x*g x

def sourcePrimitive (P : BackgroundScale) (g : ℝ → ℝ) (x : ℝ) :=
  ∫ u in P.S..x, 2*u*density P.a P.S u*g u

theorem density_smooth (a : ℝ) {S : ℝ} (hS : 0<S) : ContDiff ℝ (⊤ : ℕ∞) (density a S) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x<S
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht
    exact (inner_model a hS ht).2
  have hp := hS.trans_le (le_of_not_gt hx)
  have d : ContDiff ℝ (⊤ : ℕ∞) (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
  exact contDiffAt_const.add ((contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
    (mul_ne_zero (mul_ne_zero (by norm_num) hS.ne') hp.ne')).mul
      (d.contDiffAt.comp x (contDiffAt_id.div_const S)))

private theorem integrand_smooth (P : BackgroundScale) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => 2*x*density P.a P.S x*g x) :=
  (((contDiff_const.mul contDiff_id).mul (density_smooth _ P.hS)).mul hg)

theorem primitive_deriv (P : BackgroundScale) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    HasDerivAt (sourcePrimitive P g) (2*x*density P.a P.S x*g x) x := by
  have c := (integrand_smooth P hg).continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private theorem primitive_smooth (P : BackgroundScale) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (sourcePrimitive P g) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (primitive_deriv P hg x).differentiableAt,?_⟩
  rw [show deriv (sourcePrimitive P g)=_ from funext (fun x => (primitive_deriv P hg x).deriv)]
  exact integrand_smooth P hg

/-- g is specified first. The larger shell can be fixed while S shrinks. -/
def fluxFor (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcore : ∀ x≤P.S, g x=0) (hout : ∀ x, 2*P.S≤x → g x=0) :
    SupportedFlux P.S B where
  val x := sourcePrimitive P g x + sourceMoment P g*(cutoff (x/B)-1)
  smooth := (primitive_smooth P hg).add (contDiff_const.mul ((cutoff_smooth.comp
    (contDiff_id.div_const B)).sub contDiff_const))
  core x hx := by
    have hB : 0<B := lt_of_lt_of_le (mul_pos (by norm_num) P.hS) hsep
    have z : sourcePrimitive P g x=0 := by
      unfold sourcePrimitive
      rw [show (∫ u in P.S..x, 2*u*density P.a P.S u*g u)=∫ _ in P.S..x, (0:ℝ) from
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_ge hx] at hu
          rw [hcore u hu.2,mul_zero]]
      simp
    rw [z,cutoff_inner ((div_le_one hB).mpr (by linarith [P.hS]))]
    ring
  exterior x hx := by
    have hB : 0<B := lt_of_lt_of_le (mul_pos (by norm_num) P.hS) hsep
    have he : 2*P.S≤x := by linarith
    have z : (∫ u in (2*P.S)..x, 2*u*density P.a P.S u*g u)=0 := by
      rw [show (∫ u in (2*P.S)..x, 2*u*density P.a P.S u*g u)=∫ _ in (2*P.S)..x, (0:ℝ) from
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le he] at hu
          rw [hout u hu.1,mul_zero]]
      simp
    have c := (integrand_smooth P hg).continuous
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable P.S (2*P.S))
      (c.intervalIntegrable (2*P.S) x)
    change sourceMoment P g+_=sourcePrimitive P g x at add
    rw [z,add_zero] at add
    rw [← add,cutoff_outer ((le_div_iff₀ hB).mpr hx)]
    ring

theorem prescribed_derivative (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcore : ∀ x≤P.S, g x=0) (hout : ∀ x, 2*P.S≤x → g x=0)
    (x : ℝ) : HasDerivAt (fluxFor P hsep g hg hcore hout).val
      (2*x*density P.a P.S x*g x+sourceMoment P g*(deriv cutoff (x/B)/B)) x := by
  have c : HasDerivAt (fun t : ℝ => cutoff (t/B)) (deriv cutoff (x/B)/B) x := by
    convert ((cutoff_smooth.differentiable (by simp) (x/B)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const B)) using 1
    · funext z; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  exact (primitive_deriv P hg x).add ((c.sub_const 1).const_mul _)

theorem density_one_inner {a S x : ℝ} (hS : 0<S) (hx : x≤S) : density a S x=1 := by
  have h := (div_le_one hS).mpr hx
  have maxAt : IsLocalMax cutoff (x/S) :=
    Filter.Eventually.of_forall fun y => (cutoff_le_one y).trans_eq (cutoff_inner h).symm
  simp [density,maxAt.deriv_eq_zero]

theorem density_one_outer {a S x : ℝ} (hS : 0<S) (hx : 2*S≤x) : density a S x=1 := by
  have h := (le_div_iff₀ hS).mpr hx
  have minAt : IsLocalMin cutoff (x/S) :=
    Filter.Eventually.of_forall fun y => (cutoff_outer h).trans_le (cutoff_nonneg y)
  simp [density,minAt.deriv_eq_zero]

end Ricci5.Kummer.RadialHodge
