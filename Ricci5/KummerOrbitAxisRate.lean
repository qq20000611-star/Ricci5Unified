import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitLinkRate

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
open Metric


open scoped Matrix.Norms.Operator

def axisAction (R : ℝ) (p u : Labels) := matrixAct (normalizer (R^8) (p+u))

theorem compact_axis_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × Labels)} (cp : IsCompact K) {Φ : ℝ × Labels → E}
    (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖Φ x‖ ≤ B ∧ ∀ v : Labels, ‖v‖ ≤ 1 → ‖fderiv ℝ Φ x (0,v)‖ ≤ B := by
  obtain ⟨B,bd⟩ := cp.bddAbove_image (show ContinuousOn (fun x => ‖Φ x‖ + ‖fderiv ℝ Φ x‖) K from
    fun x hx => ((sm x hx).continuousAt.norm.add
      ((sm x hx).fderiv_right (m:=∞) (by simp)).continuousAt.norm).continuousWithinAt)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x hx
  have le : ‖Φ x‖ + ‖fderiv ℝ Φ x‖ ≤ max 0 B := (bd (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans le,?_⟩
  intro v hv
  have h : ‖((0:ℝ),v)‖ ≤ 1 := by simp [Prod.norm_def,hv]
  exact ((fderiv ℝ Φ x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans le))

theorem uniform_axis_action (C : ℝ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ p u : Labels, ‖p+u‖ ≤ C →
      DifferentiableAt ℝ (axisAction R p) u ∧ ‖axisAction R p u‖ ≤ B ∧
      ∀ v : Labels, ‖v‖ ≤ 1 → ‖fderiv ℝ (axisAction R p) u v‖ ≤ B := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  let K := Icc (-r) r ×ˢ closedBall (0:Labels) C
  let Φ := fun x : ℝ × Labels => matrixActionMap (PeriodChart.frame (argument x))
  have cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have sm (x : ℝ × Labels) (hx : x ∈ K) : ContDiffAt ℝ ∞ Φ x := by
    have a := reg _ (abs_le.mpr hx.1) _ (mem_closedBall_zero_iff.mp hx.2)
    have m : ContDiff ℝ ∞ matrixActionMap :=
      ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Mat) (F:=ChartTriple →L[ℝ] ChartTriple) matrixActionMap
    exact m.contDiffAt.comp x ((a.2.2.2.2.2.comp x argument_smooth.contDiffAt).of_le (by simp))
  obtain ⟨B,bp,bd⟩ := compact_axis_deriv cp sm
  refine ⟨min r 1,B,lt_min rp one_pos,bp,?_⟩
  intro R hr p u hu
  let x := (-((R^8)^4),p+u)
  have rt : |-((R^8)^4)| ≤ r := by
    rw [abs_neg,abs_of_nonneg (pow_nonneg (pow_nonneg hr.1.le 8) 4),←pow_mul]
    exact (pow_le_of_le_one hr.1.le (lt_min_iff.mp hr.2).2.le (by decide)).trans
      (lt_min_iff.mp hr.2).1.le
  have hx : x ∈ K := ⟨abs_le.mp rt,mem_closedBall_zero_iff.mpr hu⟩
  have d := ((sm x hx).differentiableAt (by simp)).hasFDerivAt.comp u
    ((hasFDerivAt_const (-((R^8)^4)) u).prodMk ((hasFDerivAt_id (𝕜:=ℝ) u).const_add p))
  refine ⟨d.differentiableAt,(bd x hx).1,?_⟩
  intro v hv
  have e : fderiv ℝ (axisAction R p) u v = fderiv ℝ Φ x (0,v) := DFunLike.congr_fun d.fderiv v
  rw [e]
  exact (bd x hx).2 v hv

attribute [local instance] ScaleChart.inst
variable {d D : ℝ}

theorem ScaleChart.raw_bounds (hd : 0 < d) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ScaleChart d D, ∀ x ∈ modeBall,
      ∀ l, Short l → l.length ≤ n → ‖jetList l (b.M.scaledFrame b.i b.o b.r b.t) x‖ ≤ K := by
  obtain ⟨F,fp,win⟩ := flat_jets_size
  obtain ⟨G,gp,cap⟩ := uniform_cap_order n hd D
  refine ⟨max G F,by positivity,?_⟩
  rintro ⟨M,p,s,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,eq,rp,tp,dom,geom⟩ x hx l sh len
  change ‖jetList l (M.scaledFrame i o r t) x‖ ≤ _
  cases i with
  | window w =>
    obtain ⟨_,tr⟩ := geom
    subst t
    exact (win M w o rp x l).trans (le_max_right _ _)
  | cap b side =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let z : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have yz : chartParam b side z = y :=
      ((ChartIndex.cap b side).chart_symm_param z).symm.trans eq
    have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
    have k := cap M ha (θ:=1/64) ⟨by norm_num,le_rfl⟩ strip b side z ho hs x hx' l sh len
    rw [yz] at k
    rw [rr,tt]
    exact k.trans (le_max_left _ _)


end Ricci5.Kummer.Forms.IndependentMarking
