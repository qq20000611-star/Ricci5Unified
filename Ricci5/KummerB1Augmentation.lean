import Ricci5.KummerIndependentVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The four finite constraints of B1 on the same actual family as the nonlinear
response. No Fredholm surjectivity or elliptic right inverse is presumed. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
open FibreWeight
open Gram.Nonlinear

open private component_bound from Ricci5.KummerFramingEstimates

def FiniteEstimates (M : IndependentMarking) (p : Periods) (a C : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L →
  (∀ f : Resolved → ℝ, AEStronglyMeasurable f flatMeasure →
    (∀ y, |f y| ≤ L * radiusAt a y ^ (-(5/4):ℝ)) →
    Integrable (fun y => f y * M.volumeFactor y) flatMeasure ∧
    (∀ c, (∫ y, (f y - c) * M.volumeFactor y ∂flatMeasure) = 0 ↔ c = M.scalarCoeff f) ∧
    |M.scalarCoeff f| ≤ C*L) ∧
  (∀ g : Resolved → Period, (∀ i, AEStronglyMeasurable (fun y => g y i) flatMeasure) →
    (∀ y, ‖g y‖ ≤ L * radiusAt a y ^ (-(5/4):ℝ)) →
    (∀ i, Integrable (fun y => g y i) flatMeasure) ∧
    (∀ v, moment (g - M.basisTerm v) = 0 ↔ v = harmonicCoeff p g) ∧
    ‖harmonicCoeff p g‖ ≤ C*L ∧ moment (M.removeMoments p g) = 0 ∧
    (∀ i, Integrable (fun y => M.removeMoments p g y i) flatMeasure) ∧
    (∀ y, ‖M.removeMoments p g y‖ ≤ C*L*radiusAt a y ^ (-(5/4):ℝ)))

theorem finite_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ (M : IndependentMarking) (p : Periods) (s : Tip → Bool),
      M.Realizes p s → ‖p‖ ≤ 1/8 → M.FiniteEstimates p a C := by
  obtain ⟨A,ap,scalar⟩ := weighted_scalar (β:=5/4) (by norm_num) (by norm_num)
  obtain ⟨B,bp,vec⟩ := weighted_projection (β:=5/4) (by norm_num) (by norm_num)
  refine ⟨max A B,ap.trans_le (le_max_left _ _),?_⟩
  intro a ha M p s h hp L hl
  constructor
  · intro f hf hL
    obtain ⟨hi,eq,b⟩ := scalar a ha M p s h hp L hl f hf hL
    exact ⟨hi,eq,b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)⟩
  intro f hf hL
  obtain ⟨hi,eq,b,z,ir,res⟩ := vec a ha M p s h hp L hl f hf hL
  have le := mul_le_mul_of_nonneg_right (le_max_right A B) hl
  refine ⟨hi,eq,b.trans le,z,ir,fun y =>
    (res y).trans (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg ?_ _))⟩
  exact (ha.1.trans_le (radius_lower ha.1 y)).le

theorem relative_augmentation {c C T : ℝ} (hc : 0 < c) (hC : 0 < C) (ht : 0 < T) :
    ∃ (r d A K L : ℝ) (J : ℕ → ℝ),
      0 < r ∧ 0 < d ∧ 0 < A ∧ 0 < K ∧ 0 < L ∧ (∀ n, 0 < J n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, 2*L*T*gain (R^8) < 1/2 ∧
      ∀ p : Periods, (∀ b, magnitude (p b) ∈ Icc c C) →
      ∃ (s : Tip → Bool) (M : Periods → IndependentMarking) (P : BackgroundScale),
      (∀ v, (M v).atlas = P) ∧ ∀ u ∈ ball (0:Periods) d,
        let q := relativePeriod (R^8) p u
        (M u).Realizes q s ∧
        (∀ i e, ContDiff ℝ (⊤ : ℕ∞) (bundled ((M u).field e i)) ∧
          extDeriv (bundled ((M u).field e i))=0) ∧
        (∀ i x, ∃ F : C2 ≃L[ℝ] C2, ∀ e : ℍ, e.re=0 → e≠0 →
          0<pf ((M u).field e i x) (F ∘ oriented)) ∧
        (∀ i j, (∫ y, (M u).wedgeDensity y i j ∂flatMeasure) = intersection q i j) ∧
        1/2 ≤ (M u).massOfTriple ∧ (M u).massOfTriple ≤ 1 ∧
        (intersection q).det ≠ 0 ∧ ‖(intersection q)⁻¹‖ ≤ 2 ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (fun v => (intersection (relativePeriod (R^8) p v))⁻¹) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (fun v => (intersection (relativePeriod (R^8) p v))⁻¹ - 1) u‖ ≤
          J n * (R^8)^4) ∧ (M u).FiniteEstimates q (R^8) A ∧
        (M u).ResponseEstimate (R^8) T K L := by
  obtain ⟨r,K,L,rp,kp,lp,resp⟩ := weighted_response (2*C) ht
  obtain ⟨A,ap,fin⟩ := finite_estimates
  obtain ⟨ε,J,ep,jp,jets⟩ := uniform_inverse_jets (2*C)
  obtain ⟨η,d,_,ηp,dp,_,mark⟩ := relative_periods hc hC
  have tiny : ∀ᶠ R in 𝓝 (0:ℝ), R^8 < min ε (min η 1) :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const
      (by simpa using lt_min ep (lt_min ηp one_pos))
  obtain ⟨t,tp,inc⟩ := Metric.mem_nhds_iff.mp tiny
  refine ⟨min r t,d,A,K,L,J,lt_min rp tp,dp,ap,kp,lp,jp,?_⟩
  intro R hr
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  obtain ⟨small,get⟩ := resp R ⟨hr.1,rl⟩
  have hit : R^8 < min ε (min η 1) := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact rt))
  obtain ⟨hl,hl'⟩ := lt_min_iff.mp hit
  obtain ⟨ha,hu⟩ := lt_min_iff.mp hl'
  have rp8 := pow_pos hr.1 8
  refine ⟨small,?_⟩
  intro p hp
  obtain ⟨s,M,P,atlas,sol⟩ := mark (R^8) ⟨rp8,ha⟩ p hp
  refine ⟨s,M,P,atlas,?_⟩
  intro u uin
  obtain ⟨h,info⟩ := sol u uin
  have hm (b : Tip) : magnitude (p b+u b) ≤ 2*C := (info b).2.1.2.le
  have nn : 0 ≤ 2*C := by positivity
  have nrm : ‖p+u‖ ≤ 2*C := (pi_norm_le_iff_of_nonneg nn).mpr fun b =>
    (pi_norm_le_iff_of_nonneg nn).mpr fun i => (component_bound (p b+u b) i).trans (hm b)
  obtain ⟨size,sm,bd⟩ := jets (R^8) ⟨rp8.le,hl.le⟩ p u nrm
  obtain ⟨det,inv⟩ := gram_inverse size.le
  exact ⟨h,fun i e => (M u).smooth_closed e i,(M u).definite,
    fun i j => ((M u).wedge_integral h i j).2,(M u).volume_lower h size.le,
    ((M u).total_volume h).2.2,det,inv,sm,bd,fin _ ⟨rp8,hu.le⟩ _ _ _ h size.le,
    get p u s (M u) h hm⟩

end Ricci5.Kummer.Forms.IndependentMarking
