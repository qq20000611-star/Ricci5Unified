import Ricci5.KummerCoulombControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Integrated estimate for the joint adjoint on a fixed smooth fibre. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def probeSq (S : Finset Probe) (F : Probe → Resolved → ℝ) :=
  ∑ j ∈ S, ∫ y, (F j y)^2 ∂flatMeasure

theorem probeSq_integral (S : Finset Probe) {F : Probe → Resolved → ℝ}
    (hc : ∀ j, Continuous (F j)) :
    Integrable (fun y => ∑ j ∈ S, (F j y)^2) flatMeasure ∧
    (∫ y, ∑ j ∈ S, (F j y)^2 ∂flatMeasure) = probeSq S F := by
  have hi (j) : Integrable (fun y => (F j y)^2) flatMeasure :=
    ((hc j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨integrable_finsetSum _ fun j _ => hi j,integral_finsetSum _ fun j _ => hi j⟩

theorem rowTest_vanish (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) (r : Probe) :
    (∫ y, M.rowTest f r.val y ∂flatMeasure) = 0 := by
  unfold rowTest
  rw [integral_finsetSum _ (fun i _ => (M.jacobian_stokes (hf i) r.property i).1.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_eq_zero fun i _ => (M.jacobian_stokes (hf i) r.property i).2

theorem gauge_integral_control (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (S : Finset Probe) :
    ∃ (U : Finset Probe) (K : ℝ), 0 < K ∧ S ⊆ U ∧
      ∀ (r : Probe) (f : RowFunctions), (∀ i, ScalarSmoothOnK3 (f i)) →
        probeSq S (M.gaugeB g r) ≤ K^2 * probeSq U (M.jointTest g r f) := by
  obtain ⟨b,inc,bound⟩ := M.gauge_global_control h g S
  let K := probeWeight b
  refine ⟨b.2,K,probeWeight_pos b,inc,?_⟩
  intro r f hf
  obtain ⟨ib,eb⟩ := probeSq_integral S (M.gaugeB_cont h g r)
  have ct (j : Probe) : Continuous (M.jointTest g r f j) :=
    (M.gaugeB_cont h g r j).add (M.rowTest_smooth hf j.property).continuous
  obtain ⟨it,et⟩ := probeSq_integral b.2 ct
  have ir : Integrable (M.rowTest f r.val) flatMeasure :=
    (M.rowTest_smooth hf r.property).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have le := integral_mono ib ((ir.neg.add (it.const_mul K)).const_mul K)
    (fun y => bound y r f hf)
  rw [eb, integral_const_mul,integral_add' ir.neg (it.const_mul K)] at le
  simp only [Pi.neg_apply] at le
  rw [integral_neg,M.rowTest_vanish hf r,neg_zero,zero_add,integral_const_mul,et,←mul_assoc,←sq] at le
  exact le

theorem joint_functional_bound (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ (U : Finset Probe) (D : ℝ), 0 < D ∧ ∀ (r : Probe) (f : RowFunctions),
      (∀ i, ScalarSmoothOnK3 (f i)) →
      (rowFunctional u f)^2 ≤ D^2 * probeSq U (M.jointTest g r f) := by
  obtain ⟨S,L,hl,old⟩ := M.row_functional_bound gap hu hm
  obtain ⟨U,K,hk,inc,bd⟩ := M.gauge_integral_control h g S
  refine ⟨U,L * (2 * (1 + K)),by positivity,?_⟩
  intro r f hf
  let T := M.jointTest g r f
  let B := M.gaugeB g r
  have ct (j : Probe) : Continuous (T j) :=
    (M.gaugeB_cont h g r j).add (M.rowTest_smooth hf j.property).continuous
  have nn (j) : 0 ≤ ∫ y, (T j y)^2 ∂flatMeasure := integral_nonneg fun _ => sq_nonneg _
  have np : 0 ≤ probeSq U T := Finset.sum_nonneg fun j _ => nn j
  have sub : probeSq S T ≤ probeSq U T :=
    Finset.sum_le_sum_of_subset_of_nonneg inc fun j _ _ => nn j
  have est : probeSq S (fun j => M.rowTest f j.val) ≤ 2 * (probeSq S T + probeSq S B) := by
    unfold probeSq
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have integ {a : Resolved → ℝ} (c : Continuous a) : Integrable (fun y => (a y)^2) flatMeasure :=
      (c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have it := integ (ct j)
    have ib : Integrable (fun y => (B j y)^2) flatMeasure := integ (M.gaugeB_cont h g r j)
    rw [←integral_add it ib,←integral_const_mul]
    apply integral_mono (integ (M.rowTest_smooth hf j.property).continuous) ((it.add ib).const_mul _)
    intro y
    change (M.rowTest f j.val y)^2 ≤ 2 * ((B j y + M.rowTest f j.val y)^2 + (B j y)^2)
    nlinarith [sq_nonneg (2*B j y + M.rowTest f j.val y)]
  have bk : probeSq S B ≤ K^2 * probeSq U T := bd r f hf
  have big : 2 * (1 + K^2) ≤ (2 * (1 + K))^2 := by nlinarith
  rw [mul_pow,mul_assoc]
  apply (old f hf).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
  apply est.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right big np)
  linarith only [sub,bk]

end Ricci5.Kummer.Forms.IndependentMarking
