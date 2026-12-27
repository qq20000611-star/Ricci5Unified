import Ricci5.KummerOrbitB1Rates


noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1ScaleJetsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! Constant conversion factors commute with all parameter and spatial derivatives. -/

namespace Length
variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_scale (l : ℝ) (f : E → F) (n : ℕ) :
    iteratedFDeriv ℝ n (l • f) = l • iteratedFDeriv ℝ n f := by
  induction n with
  | zero =>
    funext x
    apply ContinuousMultilinearMap.ext
    intro m
    rfl
  | succ n ih =>
    funext x
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_succ_apply_left,ih]
    erw [fderiv_const_smul_field (𝕜:=ℝ) (f:=iteratedFDeriv ℝ n f) l]
    rfl

theorem scale_read {T : ι → Set Labels} {δ : ι → ℝ} {f : ι → Labels → C2 → E}
    {n k : ℕ} {r l : ℝ} (h : MixedInteriorBounds T δ f n k r) (hl : 0 ≤ l) :
    MixedInteriorBounds T (fun i => l * δ i) (fun i => l • f i) n k r := by
  have e (i : ι) (x : C2) (j : ℕ) :
      iteratedFDeriv ℝ n (fun a => iteratedFDeriv ℝ j ((l • f i) a) x) =
      l • iteratedFDeriv ℝ n (fun a => iteratedFDeriv ℝ j (f i a) x) := by
    rw [←jet_scale]
    congr 1
    funext a
    rw [Pi.smul_apply,jet_scale]
    rfl
  obtain ⟨C,hC,b⟩ := h
  refine ⟨C,hC,?_⟩
  intro i u hu j hj x hx
  obtain ⟨val,dif⟩ := b i u hu j hj x hx
  rw [e,Pi.smul_apply,mul_left_comm C]
  constructor
  · rw [norm_smul,Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left val hl
  · intro y hy α hα
    rw [e,Pi.smul_apply,←smul_sub,norm_smul,Real.norm_of_nonneg hl,mul_assoc l]
    exact mul_le_mul_of_nonneg_left (dif y hy α hα) hl

end Length

end Ricci5.Kummer.Forms.IndependentMarking
