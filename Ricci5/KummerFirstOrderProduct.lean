import Ricci5.KummerFirstOrderRiesz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A distributional product rule for the variable coefficients in a
compactly supported chart system. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap


def chartProductDir (a f g : C2 → ℝ) (v : C2) (x : C2) :=
  a x * g x + fderiv ℝ a x v * f x

theorem ChartWeakDerivative.mul_smooth {f g a : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (hf : MemLp f 2 windowHaar)
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) :
    ChartWeakDerivative (a * f) v (chartProductDir a f g v) := by
  have ma := ha.continuous.memLp_top_of_hasCompactSupport ca windowHaar
  have da : MemLp (fun x => fderiv ℝ a x v) ⊤ windowHaar :=
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (ca.fderiv_apply ℝ v) windowHaar
  have af : MemLp (a * f) 2 windowHaar := ma.mul hf
  have ag : MemLp (a * g) 2 windowHaar := ma.mul h.1
  have df : MemLp (fun x => fderiv ℝ a x v * f x) 2 windowHaar := da.mul hf
  refine ⟨ag.add df,?_⟩
  intro φ hs hc
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  have eq := h.2 (a * φ) (ha.mul hs) hc.mul_left
  let X (x : C2) := (a * f) x * fderiv ℝ φ x v
  let Y (x : C2) := fderiv ℝ a x v * f x * φ x
  let Z (x : C2) := a x * g x * φ x
  have iX : Integrable X windowHaar := af.integrable_mul (chartDir_L2 hs hc v)
  have iY : Integrable Y windowHaar := df.integrable_mul mp
  have iZ : Integrable Z windowHaar := ag.integrable_mul mp
  have e : (fun x => f x * fderiv ℝ (a * φ) x v) = fun x => X x + Y x := by
    funext x
    simp only [X,Y,Pi.mul_apply,fderiv_mul (ha.differentiable (by simp) x)
      (hs.differentiable (by simp) x),_root_.add_apply,smul_apply,smul_eq_mul]
    ring
  have z : (fun x => g x * (a * φ) x) = Z := by
    funext x
    simp only [Z,Pi.mul_apply]
    ring
  have r : (fun x => chartProductDir a f g v x * φ x) = fun x => Z x + Y x := by
    funext x
    exact add_mul _ _ _
  rw [e,z,integral_add iX iY] at eq
  rw [r,integral_add iZ iY]
  change (∫ x, X x ∂windowHaar) = _
  linarith

theorem ChartWeakDerivative.unique_ae {f g u : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (k : ChartWeakDerivative f v u) :
    g =ᵐ[windowHaar] u := by
  apply ae_eq_of_integral_contDiff_smul_eq (h.1.locallyIntegrable (by norm_num))
    (k.1.locallyIntegrable (by norm_num))
  intro φ hs hc
  have eq := neg_injective ((h.2 φ hs hc).symm.trans (k.2 φ hs hc))
  simpa only [smul_eq_mul,mul_comm (φ _)] using eq

theorem ChartWeakDerivative.vanish_off {f g : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) :
    ∀ᵐ x ∂windowHaar, x ∉ tsupport f → g x = 0 := by
  apply (isClosed_tsupport f).isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h.1.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
  intro φ hs hc ht
  have z : (fun x => f x * fderiv ℝ φ x v) = fun _ => (0:ℝ) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from ht hx)]
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have eq := h.2 φ hs hc
  rw [z,integral_zero,eq_comm,neg_eq_zero] at eq
  simpa only [smul_eq_mul,mul_comm (φ _)] using eq

theorem ChartWeakDerivative.support_rep {f g : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) :
    ∃ u : C2 → ℝ, ChartWeakDerivative f v u ∧ tsupport u ⊆ tsupport f := by
  let u := (tsupport f).indicator g
  have eu : g =ᵐ[windowHaar] u := by
    filter_upwards [h.vanish_off] with x hx
    by_cases hx' : x ∈ tsupport f
    · exact (indicator_of_mem hx' g).symm
    exact (hx hx').trans (indicator_of_notMem hx' g).symm
  refine ⟨u,⟨(memLp_congr_ae eu).mp h.1,?_⟩,
    closure_minimal support_indicator_subset (isClosed_tsupport _)⟩
  intro φ hs hc
  rw [h.2 φ hs hc]
  congr 1
  apply integral_congr_ae
  filter_upwards [eu] with x hx
  rw [hx]

end Ricci5.Kummer.Forms.IndependentMarking
