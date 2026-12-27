import Ricci5.KummerOrbitModeSecant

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
local instance instModeTripleCostTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ}

/-- Both the energy of the normalized error difference and the remaining
comparison projection integral refer to the same two slices. -/
def ModeSlice.SecantBound (s t : ModeSlice P R) (a B L : ℝ) : Prop :=
  (∀ y, s.tripleCost t a y ≤ B) ∧
  ∀ b, Integrable (s.projectionCost t a b) flatMeasure ∧
    Integrable (s.energy (a • (s.error b - t.error b))) flatMeasure ∧
    7 * (∫ y, s.energy (a • (s.error b - t.error b)) y ∂flatMeasure) ≤
      128 * (2 * (∫ y, s.projectionCost t a b y ∂flatMeasure) +
        (3/2 + B * L) * (R^8)^4)

theorem ModeTripleRate.secants {s : Labels → ModeSlice P R} {S : Set Labels}
    {p : Labels} {m D B G L : ℝ} (rate : ModeTripleRate s S m D B)
    (gp : 0 < G) (g : DualSiteBound m D G) (bp : 0 ≤ B) (cv : Convex ℝ S)
    (band : ∀ u ∈ S, (s u).inBand m D)
    (per : ∀ u ∈ S, (s u).AtPeriod (relativePeriod (R^8) p u) L)
    {u v : Labels} (hu : u ∈ S) (hv : v ∈ S) {a : ℝ} (scale : ‖a • (u-v)‖ ≤ 1) :
    (s u).SecantBound (s v) a (3 * ((2 * bilinearSize axisCross * B * 1)^2 * G)) L := by
  have h := rate.cost gp g bp cv hu hv (band v hv) scale
  exact ⟨h,fun b => ⟨(s u).projection_integrable (s v) a b,
    (per u hu).secant_estimate (per v hv) scale b (by positivity) (Eventually.of_forall h)⟩⟩

open scoped Matrix.Norms.Operator

theorem prescribed_triple_cost {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧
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
        (s u).SecantBound (s v) ‖u-v‖⁻¹ B L ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).SecantBound (s v) a B L := by
  obtain ⟨d,r,L,B,dp,rp,lp,bp,f⟩ := prescribed_mode_rates hc hC
  obtain ⟨G,gp,g⟩ := mode_dual_control (relativeFloor_pos hc) (shiftFactor c C)
  refine ⟨d,r,L,3 * ((2 * bilinearSize axisCross * B * 1)^2 * G),dp,rp,lp,by positivity,?_⟩
  intro R hr p bounds
  obtain ⟨σ,M,P,T,s,atlas,joint,rate,band,reg⟩ := f R hr p bounds
  have per (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).AtPeriod (relativePeriod (R^8) p u) L := (reg u hu).2.2.2.2.2.2.2
  refine ⟨σ,M,P,T,s,atlas,joint,reg,?_⟩
  intro u hu v hv
  have h (a : ℝ) := rate.secants gp g bp (convex_ball _ _) band per hu hv (a:=a)
  refine ⟨h _ ?_,h⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  by_cases eq : ‖u-v‖ = 0
  · simp [eq]
  · rw [inv_mul_cancel₀ eq]

end Ricci5.Kummer.Forms.IndependentMarking
