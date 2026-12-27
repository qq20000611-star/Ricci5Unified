import Ricci5.KummerPolarCost

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Remove the radial and angular weight from the outstanding local comparison. -/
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


open Ricci5.EguchiHanson EHBolt

def LocalTangential (M : IndependentMarking) (β : SmoothPotentialTriple) : Prop :=
  ∀ (b : Tip) (j : Fin 3) (r : ℝ) (z : Link.Angle),
    let P := (M.tip b).scale
    (r,z) ∈ regularBox P →
      Link.Mode.tangential P.a r (linkPull P.a r (.cap b false) (β.val j)) z ≤
      r^3 * Real.sin z.1 / 4 * M.exactEnergy (β.val j)
        (northInv b (eulerPoint P.a (coords r z)))

def weightedRow (M : IndependentMarking) (β : SmoothPotentialTriple) (A : ℝ)
    (j : Fin 3) (y : Resolved) := criticalWeight A y * M.exactEnergy (β.val j) y

variable {M : IndependentMarking} {β : SmoothPotentialTriple} {p : Labels} {s : Tip → Bool}

theorem row_int (h : M.Realizes p s) {A : ℝ} (ha : 0 < A) (β : SmoothPotentialTriple)
    (j : Fin 3) : Integrable (M.weightedRow β A j) flatMeasure := by
  have cp := M.positiveEnergy_continuous h (β.property j)
  have e : M.negativeEnergy (β.val j) = M.positiveEnergy (β.val j) - M.exactSquare (β.val j) := by
    funext y
    rw [Pi.sub_apply,← M.energy_split h (β.property j),sub_sub_cancel]
  have cn : Continuous (M.negativeEnergy (β.val j)) := by
    rw [e]
    exact cp.sub (M.testMoment_continuous (β.property j) (M.exact_regular (β.property j)))
  exact ((criticalWeight_cont ha).mul (cp.add cn)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem cost_bound (loc : M.LocalTangential β) {A : ℝ} (ha : 0 < A)
    (b : Tip) (j : Fin 3) (r : ℝ) (z : Link.Angle) :
    let P := (M.tip b).scale
    (r,z) ∈ regularBox P →
      ‖polarCost P b (β.val j) A (r,z)‖ ≤
        1/2 * polarDensity P.a (M.weightedRow β A j ∘ northInv b) (coords r z) := by
  intro P hz
  have hx : coords r z ∈ EguchiHanson.chart P.a := ⟨hz.1.1,hz.2⟩
  have hy := euler_inside P hx hz.1.2
  have e : northInv b (eulerPoint P.a (coords r z)) = chartParam b false ⟨_,hy⟩ :=
    @ChartIndex.chart_symm_param _ (.cap b false) ⟨boltParameter 0⟩ ⟨_,hy⟩
  have he : criticalWeight A (northInv b (eulerPoint P.a (coords r z))) =
      Link.Mode.power (A^4-P.a^4) r := by
    rw [e]
    exact (shifted_chart ha 0 0 P.a r b false ⟨_,hy⟩ (euler_radius P.ha hx)).1
  have hp : 0 < Link.Mode.power (A^4-P.a^4) r := he ▸ criticalWeight_pos ha _
  have hr : P.a < r := hz.1.1
  have hs : 0 < Real.sin z.1 := Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2
  have hf := EguchiHanson.profile_pos P.ha hr
  have rp := P.ha.trans hr
  have nn : 0 ≤ polarCost P b (β.val j) A (r,z) := by
    apply mul_nonneg hp.le
    simp only [Link.Mode.tangential]
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  refine (mul_le_mul_of_nonneg_left (loc b j r z hz) hp.le).trans_eq ?_
  simp only [polarDensity,Function.comp_apply,weightedRow,he]
  change _ = 1/2 * (r^3 * Real.sin z.1 / 2 * (_ * _))
  ring

end Ricci5.Kummer.Forms.IndependentMarking
