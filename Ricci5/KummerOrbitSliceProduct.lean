import Ricci5.KummerOrbitPointTest

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

theorem mixed_add (l : List C2) {B F : C2 → Two}
    (hb : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ F) :
    mixedTwo l (B+F) = mixedTwo l B + mixedTwo l F := by
  induction l generalizing B F with
  | nil => rfl
  | cons v l ih =>
    have e : directionalTwo v (B+F) = directionalTwo v B + directionalTwo v F := by
      funext x
      simp only [directionalTwo,Pi.add_apply,fderiv_add (hb.differentiable (by simp) x)
        (hf.differentiable (by simp) x),_root_.add_apply]
    rw [mixedTwo,e,mixedTwo,mixedTwo]
    exact ih ((hb.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)
      ((hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)

theorem mixed_cut_regular (l : List C2) {r : ℝ} {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ)
    (sup : tsupport χ ⊆ closedBall (0:C2) r)
    {B : C2 → Two} (sm : ∀ x ∈ closedBall (0:C2) r, ContDiffAt ℝ ∞ B x) :
    ContDiff ℝ ∞ (mixedTwo l (χ • B)) ∧ HasCompactSupport (mixedTwo l (χ • B)) := by
  have sub : tsupport (χ • B) ⊆ closedBall (0:C2) r :=
    (tsupport_smul_subset_left (f:=χ) (g:=B)).trans sup
  apply mixed_regular l _ ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ closedBall (0:C2) r
  · exact hc.contDiffAt.smul (sm x h)
  exact (contDiffAt_const (c:=(0:Two))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun hx => h (sub hx))

theorem directional_cut {r : ℝ} {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ)
    (sup : tsupport χ ⊆ closedBall (0:C2) r)
    {B : C2 → Two} (sm : ∀ x ∈ closedBall (0:C2) r, ContDiffAt ℝ ∞ B x) (v : C2) :
    directionalTwo v (χ • B) = χ • directionalTwo v B + (fun x => fderiv ℝ χ x v) • B := by
  funext x
  by_cases h : x ∈ closedBall (0:C2) r
  · simp only [directionalTwo,fderiv_smul (hc.differentiable (by simp) x)
      ((sm x h).differentiableAt (by simp)),_root_.add_apply,
      _root_.smul_apply,ContinuousLinearMap.smulRight_apply,Pi.add_apply]
    rfl
  have z : χ =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hx => h (sup hx)
  have f : χ • B =ᶠ[𝓝 x] fun _ => 0 := z.smul (EventuallyEq.refl _ B) |>.trans
    (Eventually.of_forall fun _ => zero_smul _ _)
  simp [directionalTwo,f.fderiv_eq,z.fderiv_eq,z.self_of_nhds]

theorem flat_direction_bound (P : WedgeRows) (kn : negativeKernel P)
    {t R : ℝ} (ht : 0 < t) (lt : t < R) (v : C2) :
    ∃ H : ℝ, 0 < H ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) R ⊆ U →
      ∀ (B : C2 → Two), FlatSystem P U B →
        ballEnergy t (directionalTwo v B) ≤ H * ballEnergy R B := by
  obtain ⟨G,gp,bd⟩ := flat_mixed_estimate P kn 1 ht lt
  let d := 1+‖v‖
  have dp : 0 < d := by unfold d;positivity
  let w := d⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = d⁻¹ • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),
      inv_mul_le_iff₀ dp,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨d^2*G,by positivity,?_⟩
  intro U hu sub B h
  have e : directionalTwo v B = d • directionalTwo w B := by
    funext x
    simp only [directionalTwo,w,Pi.smul_apply,map_smul,smul_inv_smul₀ dp.ne']
  rw [e,mul_assoc]
  have eq : ballEnergy t (d • directionalTwo w B) = d^2 * ballEnergy t (directionalTwo w B) := by
    simp only [ballEnergy,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (bd U hu sub B h [w] rfl (by simpa using hw)) (sq_nonneg _)

end Ricci5.Kummer.Forms.IndependentMarking
