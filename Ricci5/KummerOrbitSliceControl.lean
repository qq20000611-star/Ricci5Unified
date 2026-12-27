import Ricci5.KummerOrbitSliceProduct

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

theorem ballEnergy_nonneg (R : ℝ) (B : C2 → Two) : 0 ≤ ballEnergy R B :=
  integral_nonneg fun _ => sq_nonneg _

theorem cut_base_bound {r R : ℝ} (lt : r < R) {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ)
    (sup : tsupport χ ⊆ closedBall (0:C2) r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : C2 → Two), (∀ x ∈ closedBall (0:C2) R, ContDiffAt ℝ ∞ B x) →
      ∀ a : ℝ, 0 ≤ a →
        2*a * (∫ x, ‖χ x • B x‖ ∂windowHaar) ≤ C * (a^2 + ballEnergy R B) := by
  let K := closedBall (0:C2) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have si : IntegrableOn (fun x => (χ x)^2) K windowHaar :=
    (hc.continuous.pow 2).continuousOn.integrableOn_compact hk
  let G := ∫ x in K, (χ x)^2 ∂windowHaar
  have gp : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  refine ⟨1+G,by positivity,?_⟩
  intro B sm a _
  have sub := sup.trans (closedBall_subset_closedBall lt.le)
  have bi : IntegrableOn (fun x => ‖B x‖^2) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((sm x hx).continuousAt.norm.pow 2).continuousWithinAt
  have ci : IntegrableOn (fun x => ‖χ x • B x‖) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx =>
      (hc.continuous.continuousAt.smul (sm x hx).continuousAt).norm.continuousWithinAt
  have out (x) (hx : x ∉ K) : ‖χ x • B x‖ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (sub h)),zero_smul,norm_zero]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero out,←integral_const_mul]
  refine (integral_mono (ci.const_mul (2*a)) ((si.const_mul (a^2)).add bi) ?_).trans ?_
  · intro x
    change 2*a*‖χ x • B x‖ ≤ a^2*(χ x)^2 + ‖B x‖^2
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith only [sq_nonneg (a*|χ x|-‖B x‖),congrArg (a^2 * ·) (sq_abs (χ x))]
  · simp only [Pi.add_apply]
    rw [integral_add (si.const_mul (a^2)) bi,integral_const_mul]
    change a^2 * G + ballEnergy R B ≤ _
    nlinarith only [sq_nonneg a,mul_nonneg gp (ballEnergy_nonneg R B)]

theorem mixed_cut_bound (P : WedgeRows) (kn : negativeKernel P) (l : List C2)
    {r R : ℝ} (hr : 0 < r) (lt : r < R)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ closedBall (0:C2) r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) R ⊆ U →
      ∀ (B : C2 → Two), FlatSystem P U B → ∀ a : ℝ, 0 ≤ a →
        2*a * (∫ x, ‖mixedTwo l (χ • B) x‖ ∂windowHaar) ≤ C * (a^2 + ballEnergy R B) := by
  induction l generalizing R χ with
  | nil =>
    obtain ⟨C,cp,est⟩ := cut_base_bound lt hc sup
    exact ⟨C,cp,fun _ _ sub B h => est B fun x hx => (h x (sub hx)).1⟩
  | cons v l ih =>
    let t := (r+R)/2
    have rt : r < t := by unfold t;linarith
    have tr : t < R := by unfold t;linarith
    let ψ := fun x => fderiv ℝ χ x v
    have dc : ContDiff ℝ ∞ ψ := (hc.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have ds : tsupport ψ ⊆ closedBall (0:C2) r :=
      (tsupport_fderiv_apply_subset ℝ (f:=χ) v).trans sup
    obtain ⟨C,cp,first⟩ := ih rt hc sup
    obtain ⟨D,dp,second⟩ := ih lt dc ds
    obtain ⟨H,hp,bd⟩ := flat_direction_bound P kn (hr.trans rt) tr v
    refine ⟨C*(1+H)+D,by positivity,?_⟩
    intro U hu sub B h a ap
    have prev := h.direction hu v
    have rx := (closedBall_subset_closedBall lt.le).trans sub
    have sb := fun x hx => (h x (rx hx)).1
    have sd := fun x hx => (prev x (rx hx)).1
    have aux (l : List C2) := mixed_cut_regular l hc sup sd
    have aux' (l : List C2) := mixed_cut_regular l dc ds sb
    let F := mixedTwo l (χ • directionalTwo v B)
    let Z := mixedTwo l (ψ • B)
    have fi : Integrable F windowHaar := (aux l).1.continuous.integrable_of_hasCompactSupport (aux l).2
    have zi : Integrable Z windowHaar := (aux' l).1.continuous.integrable_of_hasCompactSupport (aux' l).2
    have le : (∫ x, ‖(F+Z) x‖ ∂windowHaar) ≤
        (∫ x, ‖F x‖ ∂windowHaar) + ∫ x, ‖Z x‖ ∂windowHaar := by
      rw [←integral_add fi.norm zi.norm]
      exact integral_mono (fi.add zi).norm (fi.norm.add zi.norm) fun x => norm_add_le _ _
    rw [mixedTwo,directional_cut hc sup sb,mixed_add l (B:=χ • directionalTwo v B) (F:=ψ • B) (aux []).1 (aux' []).1]
    refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2*a)).trans ?_
    rw [mul_add,add_mul]
    apply add_le_add _ (second U hu sub B h a ap)
    refine (first U hu ((closedBall_subset_closedBall tr.le).trans sub) _ prev a ap).trans ?_
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ cp.le
    nlinarith only [bd U hu sub B h,ballEnergy_nonneg R B,mul_nonneg hp.le (sq_nonneg a)]

end Ricci5.Kummer.Forms.IndependentMarking
