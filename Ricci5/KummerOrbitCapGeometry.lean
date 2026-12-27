import Ricci5.KummerOrbitCapDensity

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


def localError (a : ℝ) (y : Resolved) := errorSize a ^ 2 / physicalWeight a y ^ 2

theorem localError_size {a : ℝ} (ap : 0 < a) (y : Resolved) :
    0 ≤ localError a y ∧ localError a y ≤ gain a ^ 2 ∧
    physicalWeight a y ^ 2 * localError a y = errorSize a ^ 2 := by
  have c := Real.rpow_pos_of_pos ap (5/4:ℝ)
  have lo : a^(5/4:ℝ) ≤ physicalWeight a y :=
    Real.rpow_le_rpow ap.le (radius_lower ap y) (by norm_num)
  have e : errorSize a = a^(5/4:ℝ) * gain a := by
    rw [errorSize,gain,← Real.rpow_add ap]; norm_num
  have pp := pow_pos (c.trans_le lo) 2
  unfold localError
  refine ⟨by positivity, (div_le_iff₀ pp).mpr ?_,mul_div_cancel₀ _ pp.ne'⟩
  rw [e,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.le lo 2) (sq_nonneg _)

/-- The only data here are the background marking and its normalized source,
independent of the solution operator and of the iterates. -/
def CapGeometry (M : IndependentMarking) (A : Mat) (a : ℝ) (L : Set RowJetData) (W θ : ℝ) : Prop :=
  ∀ y ∈ capZone, ∃ (b : Tip) (s : Bool) (p : affineDomain) (_ : Nonempty (ChartIndex.cap b s).domain),
    chartParam b s p = y ∧ ‖p.val.1‖ ≤ 1 ∧ radiusSq p.val < (3*coreRadius/4)^2 ∧
    M.RegularPatch A L W (W * localError a y) (.cap b s) p.val θ (θ*radiusAt a y^2)

theorem cap_mass_input (M : IndependentMarking) {l : Labels} {u : Tip → Bool}
    (h : M.Realizes l u) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) coreRadius)
    (b : Tip) (s : Bool) [Nonempty (ChartIndex.cap b s).domain]
    (p : affineDomain) (hs : radiusSq p.val < (3*coreRadius/4)^2)
    (hp : ‖p.val.1‖ ≤ 1) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) (1/64))
    {J : ℝ} {v : SmoothPotentialTriple} (bd : M.criticalEnergy a v ≤ J*(errorSize a)^2) :
    let y := chartParam b s p
    M.patchIntegral (.cap b s) p.val θ (θ*radiusAt a y^2) v ≤ (8*J/θ^4)*localError a y := by
  intro y
  have tp := ht.1
  have rp : 0 < physicalWeight a y := Real.rpow_pos_of_pos (ha.1.trans_le (radius_lower ha.1 _)) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < θ^4 * physicalWeight a y^2)
  refine ((M.cap_integral_bound h ha b s p hs hp ht v).trans
    (mul_le_mul_of_nonneg_left bd (by norm_num))).trans_eq ?_
  unfold localError
  field_simp

end Ricci5.Kummer.Forms.IndependentMarking
