import Ricci5.KummerOrbitProjectionRate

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

set_option synthInstance.maxHeartbeats 500000
local instance instErrorSecantsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ}

def ModeSlice.FirstEstimate (s t : ModeSlice P R) (a B L J E : ℝ) : Prop :=
  s.SecantBound t a B L ∧ ∀ b,
    (∫ y, s.projectionCost t a b y ∂flatMeasure) ≤ J * (R^8)^4 ∧
    (∫ y, s.energy (a • (s.error b - t.error b)) y ∂flatMeasure) ≤ E * (R^8)^4

theorem ModeSlice.SecantBound.first {a B L J : ℝ} {s t : ModeSlice P R}
    (h : s.SecantBound t a B L)
    (q : ∀ b, (∫ y, s.projectionCost t a b y ∂flatMeasure) ≤ J * (R^8)^4) :
    s.FirstEstimate t a B L J (128/7 * (2*J + 3/2 + B*L)) := by
  refine ⟨h,fun b => ⟨q b,?_⟩⟩
  linarith only [(h.2 b).2.2,q b]

theorem ModeSlice.FirstEstimate.squared {a B L J E : ℝ} {s t : ModeSlice P R}
    (h : s.FirstEstimate t a B L J E) (b : Tip) :
    Integrable (s.projectionCost t a b) flatMeasure ∧
    (∫ y, s.projectionCost t a b y ∂flatMeasure) ≤ J * (R^8)^4 ∧
    Integrable (s.energy (a • (s.error b - t.error b))) flatMeasure ∧
    (∫ y, s.energy (a • (s.error b - t.error b)) y ∂flatMeasure) ≤ E * (R^8)^4 :=
  ⟨(h.1.2 b).1,(h.2 b).1,(h.1.2 b).2.1,(h.2 b).2⟩

open scoped Matrix.Norms.Operator

/-- Uniform O(a²) bounds in L² for first relative differences of the
projection and of the error between the cutoff and the harmonic representative.
The bounds hold at every pair of parameters, with a = R⁸. -/
theorem prescribed_error_secants_cover {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).FirstEstimate (s v) ‖u-v‖⁻¹ B L J E ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).FirstEstimate (s v) a B L J E := by
  obtain ⟨d,r,L,B,J,K,H,dp,rp,lp,bp,jp,hp,f⟩ := prescribed_mode_fields hc hC
  have mp := relativeFloor_pos hc
  obtain ⟨G,gp,g⟩ := mode_dual_control mp (shiftFactor c C)
  obtain ⟨F,fp,mark⟩ := marked_projection_bound mp (shiftFactor c C) hp
    (by positivity : 0 ≤ C+d)
  obtain ⟨η,ep,small⟩ := orbit_gain_uniform K
  let W := tripleRateCost B G
  let Z := projectionLimit W (orbitRateCost J G) (K^2) (3*F^2)
  have wp : 0 ≤ W := by unfold W tripleRateCost; positivity
  have zp : 0 ≤ Z := by unfold Z projectionLimit orbitRateCost cutMassLimit; positivity
  refine ⟨d,min r η,L,W,Z,128/7 * (2*Z + 3/2 + W*L),dp,by positivity,lp,wp,zp,by positivity,?_⟩
  intro R hr p bounds
  obtain ⟨rr,re⟩ := lt_min_iff.mp hr.2
  obtain ⟨σ,M,P,T,s,atlas,joint,rate,corr,diff,cal,band,reg⟩ := f R ⟨hr.1,rr⟩ p bounds
  have per (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).AtPeriod (relativePeriod (R^8) p u) L := (reg u hu).2.2.2.2.2.2.2
  have sites (y) : ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
      z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y := by
    obtain ⟨z,i,j,k,_⟩ := rate 0 (mem_ball_self dp) y
    exact ⟨z,i,j,k⟩
  refine ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,?_⟩
  intro u hu v hv
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun b => (mag_sup _).1.trans (bounds b).2
  have pv := (norm_add_le p v).trans (add_le_add np (mem_ball_zero_iff.mp hv).le)
  have mk := mark (band u hu) (band v hv) (cal u hu).2 (cal v hv).2 (diff u hu v hv) pv
  have h (a : ℝ) (ha : ‖a • (u-v)‖ ≤ 1) :
      (s u).FirstEstimate (s v) a W L Z (128/7 * (2*Z + 3/2 + W*L)) :=
    (rate.secants gp g bp (convex_ball _ _) band per hu hv ha).first
      (rate.projected_step corr gp g bp jp fp (convex_ball _ _) hu hv (band u hu)
        (cal v hv).1 (small R ⟨hr.1,re⟩) mk ha)
  refine ⟨h _ ?_,h⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  by_cases eq : ‖u-v‖ = 0
  · simp [eq]
  · rw [inv_mul_cancel₀ eq]

theorem prescribed_error_secants {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).FirstEstimate (s v) ‖u-v‖⁻¹ B L J E ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).FirstEstimate (s v) a B L J E := by
  obtain ⟨d,r,L,B,J,E,dp,rp,lp,bp,jp,ep,f⟩ := prescribed_error_secants_cover hc hC
  refine ⟨d,r,L,B,J,E,dp,rp,lp,bp,jp,ep,?_⟩
  intro R hr p hp
  obtain ⟨σ,M,P,T,s,atlas,joint,_,_,reg,est⟩ := f R hr p hp
  exact ⟨σ,M,P,T,s,atlas,joint,reg,est⟩

end Ricci5.Kummer.Forms.IndependentMarking
