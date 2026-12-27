import Ricci5.KummerOrbitFieldSplit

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
local instance instFieldMassLocalTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {R K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {g : GaugeMetric} {Z : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

attribute [local instance] ScaleChart.inst

def actualError (M : IndependentMarking) (b : Tip) (V : GlobalModeForm) :=
  M.comparisonField b - M.inAtlas V

def actualCost (M : IndependentMarking) (b : Tip) (V : GlobalModeForm) (y : Resolved) :=
  M.formEnergy (M.atlas.frame y) (M.actualError b V y)

theorem GlobalModeData.actual_cost (data : M.GlobalModeData A u g Z P Q) (b : Tip) :
    M.actualCost b (P b) =ᵐ[flatMeasure] M.errorEnergy b (Z b) := by
  filter_upwards [(data.full b).in_frame] with y hy
  simp only [actualCost,actualError,errorEnergy,comparisonError,Pi.sub_apply,hy]

theorem GlobalModeData.actual_cont (data : M.GlobalModeData A u g Z P Q)
    (hs : (M.tip b).scale.S < modeShell) (s : ModeSite) :
    ContinuousOn (s.read M (M.actualError b (Q b))) modeBall := by
  have c : ContinuousOn (s.read M (M.comparisonField b)) modeBall :=
    (s.read_regular (comparison_probe hs).1).congr (s.comparison_read M b)
  have n := (data.projected b).read_continuous (data.normal_local b) s
  apply (c.sub n).congr
  intro x _
  simp only [ModeSite.read,zoomField,actualError,Pi.sub_apply,map_sub]

theorem GlobalModeData.actual_decomposition (data : M.GlobalModeData A u g Z P Q)
    (sol : M.PointwiseSolution A (R^8) K q D H u) (b : Tip) :
    M.actualError b (Q b) = M.actualError b (P b) +
      fun y => tripleMap (M.limitTriple A u (M.atlas.frame y)) (M.seedMoment A u b) := by
  funext y
  simp only [actualError,Pi.add_apply,Pi.sub_apply,data.actual_split sol]
  abel

theorem ScaleChart.normal_error_control {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ z : ScaleChart d D,
      ∀ {R K q E H : ℝ} {u : ℕ → SmoothPotentialTriple}, 0 < R →
      z.M.PointwiseSolution z.A (R^8) K q E H u → |K * gain (R^8)| ≤ 1/8 →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ b x, x ∈ modeBall →
      ‖z.site.read z.M (z.M.actualError b (Q b)) x‖^2 ≤
        G * (z.M.actualCost b (P b) (z.site.point x) + 8 * rowSquare (z.M.seedMoment z.A u b)) := by
  obtain ⟨G,gp,ctrl⟩ := field_control hd D
  refine ⟨2*G,by positivity,?_⟩
  intro z R K q E H u hr sol sm g Z P Q data b x hx
  let y := z.site.point x
  let v := z.M.seedMoment z.A u b
  let U := z.M.actualError b (P b)
  let W := fun y => tripleMap (z.M.limitTriple z.A u (z.M.atlas.frame y)) v
  let L := z.site.read z.M
  have l : (L (z.M.actualError b (Q b))) x = L U x + L W x := by
    rw [data.actual_decomposition sol]
    simp only [L,ModeSite.read,zoomField,Pi.add_apply,map_add];rfl
  have a : ‖L U x‖^2 ≤ G * z.M.actualCost b (P b) y := ctrl z U x hx
  have c : ‖L W x‖^2 ≤ G * (8 * rowSquare v) := (ctrl z W x hx).trans
    (mul_le_mul_of_nonneg_left (sol.positive_cost hr z.h z.det z.hn sm y v) gp.le)
  change ‖L (z.M.actualError b (Q b)) x‖^2 ≤ 2 * G * (z.M.actualCost b (P b) y + 8 * rowSquare v)
  rw [l]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  linarith only [a,c,sq_nonneg (‖L U x‖ - ‖L W x‖)]


def normalErrorMass {d D : ℝ} (z : ScaleChart d D) (b : Tip) (V : GlobalModeForm) (ρ : ℝ) :=
  ∫ x in closedBall (0:C2) ρ, ‖z.site.read z.M (z.M.actualError b V) x‖^2 ∂windowHaar

theorem ScaleChart.normal_error_mass {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ z : ScaleChart d D,
      ∀ {R K q E H : ℝ} {u : ℕ → SmoothPotentialTriple}, 0 < R →
      z.M.PointwiseSolution z.A (R^8) K q E H u → |K * gain (R^8)| ≤ 1/8 →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ b,
      (z.M.tip b).scale.S < modeShell → Integrable (z.M.errorEnergy b (Z b)) flatMeasure →
      ∀ ρ < (1:ℝ)/2, (z.r*z.t)^2 * normalErrorMass z b (Q b) ρ ≤
        G * ((∫ y, z.M.errorEnergy b (Z b) y ∂flatMeasure) + 8 * rowSquare (z.M.seedMoment z.A u b)) := by
  obtain ⟨G,gp,ctrl⟩ := normal_error_control hd D
  refine ⟨2*G,by positivity,?_⟩
  intro z R K q E H u hr sol sm g Z P Q data b hs i ρ hp
  let T := closedBall (0:C2) ρ
  let v := z.M.seedMoment z.A u b
  let f := fun x => ‖z.site.read z.M (z.M.actualError b (Q b)) x‖^2
  have sub : T ⊆ modeBall := closedBall_subset_ball hp
  have fi : IntegrableOn f T windowHaar :=
    (((data.actual_cont hs z.site).mono sub).norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have j := i.congr (data.actual_cost b).symm
  have n : 0 ≤ rowSquare v := Finset.sum_nonneg (s:=Finset.univ) fun j _ => mul_self_nonneg (v j)
  have nn (y) : 0 ≤ G * (z.M.actualCost b (P b) y + 8 * rowSquare v) :=
    mul_nonneg gp.le (add_nonneg (formEnergy_nonneg z.h (z.M.atlas.frame_active _) _) (by positivity))
  have l := zoom_integral_le z.i z.o z.rp z.tp (isCompact_closedBall (0:C2) ρ)
    (fun _ hx => (z.active (sub hx)).1) ((j.add (integrable_const (8 * rowSquare v))).const_mul G)
    nn fi (fun x hx => ctrl z hr sol sm data b x (sub hx))
  simp only [Pi.add_apply,integral_const_mul,integral_add j (integrable_const _),
    integral_congr_ae (data.actual_cost b)] at l
  simp at l
  have area : 1/2 ≤ 2 * Complex.normSq z.i.areaCoefficient := by
    have az : 1/4 ≤ Complex.normSq z.i.areaCoefficient := z.site.area_bounds.1
    linarith only [az]
  have nn' : 0 ≤ (z.r*z.t)^2 * ∫ x in T, f x ∂windowHaar :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have a := (mul_le_mul_of_nonneg_right area nn').trans l
  change (z.r*z.t)^2 * (∫ x in T, f x ∂windowHaar) ≤
    2*G * ((∫ y, z.M.errorEnergy b (Z b) y ∂flatMeasure) + 8 * rowSquare v)
  linarith only [a]

end Ricci5.Kummer.Forms.IndependentMarking
