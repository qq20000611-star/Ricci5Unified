import Ricci5.KummerOrbitNaturalDerivative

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


open PoleFrame
open private quat_smoothAt from Ricci5.KummerPeriodFraming

def admissibleFrame (s : Tip → Bool) : Set Labels :=
  {q | ∀ b, 0 < magnitude (q b) ∧ 0 < rad (s b) (unitPart (q b) 0)}

def frameProfile (s : Tip → Bool) (q : Labels) : Tip → ℍ × ℝ × ℝ :=
  fun b => (spin (s b) (q b), capRatio (q b), shellRatio (q b))

def observedFrame (R : ℝ) (M : IndependentMarking) : Tip → ℍ × ℝ × ℝ :=
  fun b => ((M.tip b).rotation,(M.tip b).scale.a / R^8,(M.tip b).scale.S / R^2)

theorem frame_realization {R : ℝ} (hr : 0 < R) {M : IndependentMarking}
    {p u : Labels} {s : Tip → Bool} (h : M.Realizes (relativePeriod (R^8) p u) s) :
    p+u ∈ admissibleFrame s ∧ observedFrame R M = frameProfile s (p+u) := by
  have eq (b : Tip) : (M.tip b).rotation = spin (s b) ((p+u) b) := by
    have e (i) : unitPart (relativePeriod (R^8) p u b) i = unitPart ((p+u) b) i := by
      rw [unitPart,relativePeriod,magnitude_scale _ (by positivity),Pi.smul_apply,
        smul_eq_mul,mul_div_mul_left _ _ (by positivity : (R^8)^2 ≠ 0)]
      rfl
    rw [(h b).1]
    simp only [spin,e]
  constructor
  · intro b
    constructor
    · have z := (h b).2.1
      rw [relativePeriod,magnitude_scale _ (by positivity)] at z
      exact pos_of_mul_pos_right (z ▸ mul_pos Real.pi_pos (pow_pos (M.tip b).scale.ha 2) :
        0 < (R^8)^2 * magnitude (p b + u b)) (by positivity)
    · by_contra! he
      have t := (M.tip b).unit
      rw [eq,spin,Real.sqrt_eq_zero_of_nonpos he] at t
      simp at t
  · funext b
    obtain ⟨a,l⟩ := M.ratios hr h b
    simp only [observedFrame,frameProfile,eq,a,l,Pi.add_apply,
      mul_div_cancel_left₀ _ (by positivity : R^8 ≠ 0),
      mul_div_cancel_left₀ _ (by positivity : R^2 ≠ 0)]

private theorem spin_regular {p : Period} {s : Bool} (hp : 0 < magnitude p)
    (pos : 0 < rad s (unitPart p 0)) : ContDiffAt ℝ ∞ (spin s) p := by
  have a := part_smooth hp 0
  have b := part_smooth hp 1
  have c := part_smooth hp 2
  have d : ContDiffAt ℝ ∞ (fun q => rad s (unitPart q 0)) p := by
    cases s
    · exact contDiffAt_const.mul (contDiffAt_const.add a)
    · exact contDiffAt_const.mul (contDiffAt_const.sub a)
  have e : ContDiffAt ℝ ∞ (fun q => seed s (unitPart q 0) (unitPart q 1) (unitPart q 2)) p := by
    cases s
    · exact quat_smoothAt (contDiffAt_const.add a) contDiffAt_const c.neg b
    · exact quat_smoothAt c.neg b (contDiffAt_const.sub a) contDiffAt_const
  exact ((d.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne').smul e

theorem frame_regular {q : Labels} {s : Tip → Bool} (hq : q ∈ admissibleFrame s) :
    ContDiffAt ℝ ∞ (frameProfile s) q := by
  apply contDiffAt_pi.mpr
  intro b
  obtain ⟨hp,hr⟩ := hq b
  have a : ContDiffAt ℝ ∞ capRatio (q b) :=
    ((mag_smooth hp).div_const Real.pi).sqrt (div_pos hp Real.pi_pos).ne'
  have l : ContDiffAt ℝ ∞ shellRatio (q b) :=
    (a.sqrt (ratio_pos hp).1.ne').sqrt (Real.sqrt_pos.mpr (ratio_pos hp).1).ne'
  exact ((spin_regular hp hr).prodMk (a.prodMk l)).comp q
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Tip => Period) b).contDiff.contDiffAt


def frameInterior (C d : ℝ) (s : Tip → Bool) :=
  closedBall (0:Labels) (C+d) ∩ ⋂ v ∈ (admissibleFrame s)ᶜ, {p | d/2 ≤ dist v p}

theorem frame_interior_bounds (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℕ → ℝ, (∀ n, 0 < B n) ∧ ∀ s, ∀ q ∈ frameInterior C d s,
      ∀ n, ‖iteratedFDeriv ℝ n (frameProfile s) q‖ ≤ B n := by
  have one (n : ℕ) (s : Tip → Bool) : ∃ B : ℝ, ∀ q ∈ frameInterior C d s,
      ‖iteratedFDeriv ℝ n (frameProfile s) q‖ ≤ B := by
    have cp : IsCompact (frameInterior C d s) :=
      (isCompact_closedBall _ _).inter_right (isClosed_iInter fun _v => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_const.dist continuous_id))
    have ct : ContinuousOn (fun q => ‖iteratedFDeriv ℝ n (frameProfile s) q‖)
        (frameInterior C d s) := by
      intro q hq
      have ok : q ∈ admissibleFrame s := by
        by_contra bad
        have t : d/2 ≤ dist q q := mem_iInter₂.mp hq.2 q bad
        exact (half_pos hd).not_ge (by simpa using t)
      have hlt : (n:WithTop ℕ∞) < (↑(⊤:ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
      exact ((frame_regular ok).differentiableAt_iteratedFDeriv hlt).continuousAt.norm.continuousWithinAt
    obtain ⟨B,b⟩ := cp.bddAbove_image ct
    exact ⟨B,fun q hq => b (mem_image_of_mem _ hq)⟩
  choose A ha using one
  choose B hb using fun n => (finite_range (A n)).bddAbove
  exact ⟨fun n => max (B n) 1,fun n => one_pos.trans_le (le_max_right _ _),
    fun s q hq n => (ha n s q hq).trans
      ((hb n (mem_range_self s)).trans (le_max_left _ _))⟩

theorem uniform_observed_frames (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℕ → ℝ, (∀ n, 0 < B n) ∧ ∀ R : ℝ, 0 < R → ∀ p : Labels, ‖p‖ ≤ C →
      ∀ (s : Tip → Bool) (M : Labels → IndependentMarking),
      (∀ u ∈ ball (0:Labels) d, (M u).Realizes (relativePeriod (R^8) p u) s) →
      ∀ u ∈ ball (0:Labels) (d/2), ContDiffAt ℝ ∞ (observedFrame R ∘ M) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (observedFrame R ∘ M) u‖ ≤ B n := by
  obtain ⟨B,bp,bd⟩ := frame_interior_bounds C hd
  refine ⟨B,bp,?_⟩
  intro R hr p hp s M real u hu
  have small := mem_ball_zero_iff.mp hu
  have big : u ∈ ball (0:Labels) d := ball_subset_ball (half_le_self hd.le) hu
  have eq : observedFrame R ∘ M =ᶠ[𝓝 u] (fun v => frameProfile s (p+v)) := by
    filter_upwards [isOpen_ball.mem_nhds big] with v hv using
      (frame_realization hr (real v hv)).2
  refine ⟨((frame_regular (frame_realization hr (real u big)).1).comp u
    (contDiffAt_const.add contDiffAt_id)).congr_of_eventuallyEq eq,?_⟩
  intro n
  rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_comp_add_left]
  apply bd s _ _ n
  refine ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
    (add_le_add hp (mem_ball_zero_iff.mp big).le)),mem_iInter₂.mpr ?_⟩
  intro v bad
  by_contra! h
  have fit : v-p ∈ ball (0:Labels) d := by
    rw [mem_ball_zero_iff,← dist_eq_norm]
    have t := dist_triangle v (p+u) p
    rw [dist_eq_norm (p+u) p,add_sub_cancel_left] at t
    have close : dist v (p+u) < d/2 := lt_of_not_ge h
    linarith only [close,small,t]
  have ok := (frame_realization hr (real _ fit)).1
  rw [add_sub_cancel] at ok
  exact bad ok

open scoped Matrix.Norms.Operator
theorem framed_spatial_metrics {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S G : ℕ → ℝ, (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ u, (M u).atlas = P) ∧
      (∀ u ∈ ball (0:Labels) (d/2), ContDiffAt ℝ ∞ (observedFrame R ∘ M) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (observedFrame R ∘ M) u‖ ≤ G n) ∧
      (∀ u ∈ ball (0:Labels) d,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer (R^8) (p+z)) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (forwardShift (R^8) p - id) u‖ ≤ S n * (R^8)^4) ∧
        (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    natural_spatial_metrics hc hC
  obtain ⟨G,gp,bounds⟩ := uniform_observed_frames C hd
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,sol,coord⟩ := fam R hr p band
  have pn : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  exact ⟨s,M,P,T,atlas,bounds R hr.1 p pn s M (fun u hu => (sol u hu).2.2.2.1),sol,coord⟩

end Ricci5.Kummer.Forms.IndependentMarking
