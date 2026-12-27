import Ricci5.KummerOrbitCorrectionCritical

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
local instance instResponseMajorantTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {P : BackgroundScale}
  {d m D R k θ : ℝ} {u : Labels}

theorem ScaleChart.common (b : ScaleChart m D) (em : b.M = M u) (atlas : ∀ w, (M w).atlas = P)
    (S : Set Labels) : CommonSite M S b.site := by
  intro w _
  have a := b.active
  unfold ModeSite.active zoomDomain activeChart at a ⊢
  rw [em,atlas] at a
  rwa [atlas]

attribute [local instance] ScaleChart.inst

theorem response_pointwise (hm : 0 < m) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {M : Labels → IndependentMarking} {A : Labels → Mat}
      {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {P : BackgroundScale}
      {d : ℝ} {u : Labels}, VariationData M A T P (closedBall 0 d) →
      (∀ w, (M w).atlas = P) → 0 < d → u ∈ ball (0:Labels) (d/2) →
      ∀ (p : Labels) (L : ℝ), 0 ≤ L →
      (∀ y, ∃ b : ScaleChart m D, b.M = M u ∧ b.y = y ∧ ‖b.site.backgroundRate M A p u 0‖ ≤ L) →
      ∀ y, ‖responseLoad M A T p u y‖^2 ≤
        2*‖gramRate M A p u y‖^2 +
        (32 * rowOperatorBound^2 * G * L^2) * (M u).variationDensity (correctionOrbit T u) y := by
  obtain ⟨G,gp,ctrl⟩ := ScaleChart.variation_control hm D
  refine ⟨G,gp,?_⟩
  intro M A T P d u a atlas hd hu p L lp sites y
  obtain ⟨b,em,ey,vl⟩ := sites y
  have v : u ∈ ball (0:Labels) d := ball_subset_ball (by linarith : d/2 ≤ d) hu
  have w := ball_subset_closedBall v
  have h : AllFrames (correctionOrbit T u) := (a.row u w u w).frames
  have hx : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  have act : ∀ᶠ z in 𝓝 u, b.site.active (M z) :=
    Eventually.of_forall fun z => b.common em atlas univ z (mem_univ _)
  have z := ctrl b _ h 0 hx
  rw [em] at z
  have eq : b.site.point 0 = y := by
    change b.i.chart.symm (zoom b.o b.r b.t 0) = y
    simpa [zoom] using b.eq.trans ey
  have l := b.site.load_bound act h hx ((a.background_reg hd b.site (u,0)
    ⟨hu,hx⟩).differentiableAt (by simp)) p lp z vl
  rwa [eq] at l

theorem row_mass_add {W f g : Resolved → ℝ} {B C E J : ℝ}
    (fi : Integrable (fun y => W y * f y) flatMeasure)
    (gi : Integrable (fun y => W y * g y) flatMeasure)
    (bf : (∫ y, W y * f y ∂flatMeasure) ≤ B*E)
    (bg : (∫ y, W y * g y ∂flatMeasure) ≤ C*E) (jp : 0 ≤ J) :
    (∫ y, W y * (2*f y + J*g y) ∂flatMeasure) ≤ (2*B+J*C)*E := by
  simp only [mul_add,mul_left_comm (W _) (2:ℝ),mul_left_comm (W _) J]
  rw [integral_add (fi.const_mul 2) (gi.const_mul J),integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left bf (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left bg jp)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
