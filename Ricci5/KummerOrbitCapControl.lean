import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCapIntegral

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


def CapControl (M : IndependentMarking) (a : ℝ) (v : SmoothPotentialTriple) (F : ℝ) : Prop :=
  M.criticalEnergy a v ≤ F ∧
    ∀ y ∈ capZone, ∃ (b : Tip) (s : Bool) (p : affineDomain)
      (_ : Nonempty (ChartIndex.cap b s).domain),
      chartParam b s p = y ∧ ‖p.val.1‖ ≤ 1 ∧ radiusSq p.val < (3*coreRadius/4)^2 ∧
      ∀ θ ∈ Ioc (0:ℝ) (1/64),
        closedBall (0:C2) 2 ⊆ M.zoomDomain (.cap b s) p.val θ (θ*radiusAt a y^2) ∧
        θ^4 * physicalWeight a y^2 * M.capIntegral a b s p θ v ≤ 8*F

theorem cap_control (M : IndependentMarking) {l : Labels} {u : Tip → Bool}
    (h : M.Realizes l u) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) coreRadius)
    {v : SmoothPotentialTriple} {F : ℝ} (bd : M.criticalEnergy a v ≤ F) :
    M.CapControl a v F := by
  refine ⟨bd,?_⟩
  intro y hy
  obtain ⟨b,s,p,eq,hs,hp⟩ := capZone_short hy
  subst y
  let : Nonempty (ChartIndex.cap b s).domain := ⟨p⟩
  refine ⟨b,s,p,this,rfl,hp,hs,?_⟩
  intro θ ht
  exact ⟨(M.cap_zoom_active ha b s p hs hp ht).1,
    (M.cap_integral_bound h ha b s p hs hp ht v).trans
      (mul_le_mul_of_nonneg_left bd (by norm_num))⟩

theorem cap_control_step (M : IndependentMarking) {l : Labels} {u : Tip → Bool}
    (h : M.Realizes l u) (det : M.densityClose) {A : Mat} (hn : A * intersection l * Aᵀ = 1)
    {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple}
    (sol : ∀ α, M.SolvesBalanceStep g A α (T α))
    {R K B J : ℝ} (hr : R ∈ Ioo (0:ℝ) coreRadius) (small : 8*K^4*R^(13/2:ℝ) ≤ 1)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal (T originTriple) y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2)
    (neg : M.criticalNegative (R^8) (T originTriple) ≤ J*(errorSize (R^8))^2)
    {α : SmoothPotentialTriple} (prev : M.WeightedEnergyBall (R^8) K α) :
    M.CapControl (R^8) (T α) ((2*(B+J)+1)*(errorSize (R^8))^2) := by
  have ap := pow_pos hr.1 8
  have ha : R^8 ∈ Ioc (0:ℝ) coreRadius := ⟨ap,
    (pow_le_of_le_one hr.1.le (hr.2.le.trans core_le_one)
      (by decide : (8:ℕ) ≠ 0)).trans hr.2.le⟩
  have step (a b) (wa : M.WeightedEnergyBall (R^8) K a) (wb : M.WeightedEnergyBall (R^8) K b) :=
    (sol a).energy_contraction (sol b) h hn det (wa.uniform h ap) (wb.uniform h ap)
  apply M.cap_control h ha
  refine (critical_total_transfer h hr.1 step prev).trans ?_
  rw [M.critical_split h ap]
  linarith only [pos,neg,mul_le_mul_of_nonneg_right small (sq_nonneg (errorSize (R^8)))]

end Ricci5.Kummer.Forms.IndependentMarking
