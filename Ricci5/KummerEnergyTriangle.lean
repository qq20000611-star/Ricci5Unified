import Ricci5.KummerFirstEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A squared triangle bound using only the positive summand after integration. -/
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


theorem positive_triangle (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {a b c : RealCovector} (ha : SmoothCovector a)
    (hb : SmoothCovector b) (hc : SmoothCovector c) (y : Resolved) :
    M.positiveEnergy (c-a) y ≤
      2*M.positiveEnergy (c-b) y + 2*M.positiveEnergy (b-a) y := by
  have z := (M.energy_signs h ((c-b)-(b-a)) y).1
  have e : M.pairedDerivative (c-a) y =
      M.pairedDerivative (c-b) y + M.pairedDerivative (b-a) y := by
    rw [M.pairedDerivative_sub hc ha,M.pairedDerivative_sub hc hb,M.pairedDerivative_sub hb ha]
    simp only [Pi.sub_apply,sub_add_sub_cancel]
  unfold positiveEnergy planeCoeff at z ⊢
  rw [M.pairedDerivative_sub (smoothCovector_sub hc hb) (smoothCovector_sub hb ha),
    Pi.sub_apply,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub] at z
  rw [e,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add]
  linarith only [z]

theorem exact_integral_triangle (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {a b c : RealCovector} (ha : SmoothCovector a)
    (hb : SmoothCovector b) (hc : SmoothCovector c) :
    (∫ y, M.exactEnergy (c-a) y ∂flatMeasure) ≤
      2*(∫ y, M.exactEnergy (c-b) y ∂flatMeasure) +
      2*(∫ y, M.exactEnergy (b-a) y ∂flatMeasure) := by
  have e {d : RealCovector} (hd : SmoothCovector d) :
      (∫ y, M.exactEnergy d y ∂flatMeasure) = 2 * ∫ y, M.positiveEnergy d y ∂flatMeasure :=
    (M.exactEnergy_integral h hd).2.trans (congrArg (2 * ·) (M.paired_energy_identity h hd).2.2)
  have x := (M.paired_energy_identity h (smoothCovector_sub hc hb)).1
  have z := (M.paired_energy_identity h (smoothCovector_sub hb ha)).1
  have r := integral_mono (M.paired_energy_identity h (smoothCovector_sub hc ha)).1
    ((x.const_mul 2).add (z.const_mul 2)) (M.positive_triangle h ha hb hc)
  simp only [Pi.add_apply] at r
  rw [integral_add (x.const_mul 2) (z.const_mul 2),integral_const_mul,integral_const_mul] at r
  rw [e (smoothCovector_sub hc ha),e (smoothCovector_sub hc hb),e (smoothCovector_sub hb ha)]
  linarith only [r]

theorem energyGap_triangle (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (c b a : SmoothPotentialTriple) :
    M.energyGap c a ≤ 2*M.energyGap c b + 2*M.energyGap b a := by
  have e (u v : SmoothPotentialTriple) : M.energyGap u v =
      ∑ i, ∫ y, M.exactEnergy (u.val i - v.val i) y ∂flatMeasure :=
    integral_finsetSum _ fun i _ =>
      (M.exactEnergy_integral h (smoothCovector_sub (u.property i) (v.property i))).1
  rw [e,e,e,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => M.exact_integral_triangle h
    (a.property i) (b.property i) (c.property i)

theorem energyGap_self (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) (a : SmoothPotentialTriple) :
    M.energyGap a a = 0 := by
  refine le_antisymm ((M.energyGap_le_rows h det a a).trans ?_) (M.energyGap_nonneg h a a)
  have z (y) : M.tripleRowEnergy (a.val-a.val) y = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.sub_apply,rowEnergy,M.pairedDerivative_sub (a.property i) (a.property i),sub_self]
    simp
  simp only [z,integral_zero,mul_zero,le_refl]


end Ricci5.Kummer.Forms.IndependentMarking
