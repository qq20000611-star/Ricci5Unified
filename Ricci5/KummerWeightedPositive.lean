import Ricci5.KummerWeightedAxisDefect

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The weighted positive component closes under iteration. The negative
component is not prescribed by the rows. -/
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


def positiveTotal (M : IndependentMarking) (α : SmoothPotentialTriple) (y : Resolved) :=
  ∑ i, M.positiveEnergy (α.val i) y

def negativeTotal (M : IndependentMarking) (α : SmoothPotentialTriple) (y : Resolved) :=
  ∑ i, M.negativeEnergy (α.val i) y

def AxisBudget (M : IndependentMarking) (A : Mat) (a K : ℝ) : Prop :=
  ∀ y i j, physicalWeight a y * |M.axisGram A y i j - (1:Mat) i j| ≤ K*errorSize a/8

def NegativeBudget (M : IndependentMarking) (a K : ℝ) (α : SmoothPotentialTriple) : Prop :=
  ∀ y, (physicalWeight a y)^2 * M.negativeTotal α y ≤ (K*errorSize a)^2/2

theorem WeightedEnergyBall.quadratic {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K : ℝ} {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall a K α)
    (h : M.Realizes p s) (ha : 0 < a) (hk : 0 ≤ K) (sm : K*gain a ≤ 1/8)
    (y : Resolved) (i j : Fin 3) :
    physicalWeight a y * |M.quadraticRows α.val y i j| ≤ K*errorSize a/8 := by
  have le (k) : M.exactEnergy (α.val k) y ≤ M.tripleEnergy α.val y :=
    Finset.single_le_sum (f:=fun l => M.exactEnergy (α.val l) y)
      (fun l _ => M.exactEnergy_nonneg h _ _) (Finset.mem_univ k)
  have lo : 0 ≤ K*gain a := mul_nonneg hk (Real.rpow_pos_of_pos ha _).le
  have bound : M.exactEnergy (α.val j) y ≤ (1/8:ℝ)^2 :=
    ((le j).trans (w.uniform h ha y)).trans (pow_le_pow_left₀ lo sm 2)
  have pos : 0 < errorSize a := Real.rpow_pos_of_pos ha _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  apply (mul_le_mul_of_nonneg_left (M.exact_pair_cauchy h (α.val i) (α.val j) y)
    (sq_nonneg (physicalWeight a y))).trans
  rw [← mul_assoc]
  have iw := (mul_le_mul_of_nonneg_left (le i) (sq_nonneg (physicalWeight a y))).trans (w y)
  apply (mul_le_mul iw bound (M.exactEnergy_nonneg h _ _) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem WeightedEnergyBall.gram_bound {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {a K : ℝ} {α : SmoothPotentialTriple} (w : M.WeightedEnergyBall a K α)
    (h : M.Realizes p s) (ha : 0 < a) (hk : 0 ≤ K) (sm : K*gain a ≤ 1/8)
    {A : Mat} (ax : M.AxisBudget A a K) (y : Resolved) (i j : Fin 3) :
    physicalWeight a y * |M.gramForcing A α.val y i j| ≤ K*errorSize a/8 := by
  have z := ax y i j
  rw [abs_sub_comm] at z
  have q := w.quadratic h ha hk sm y i j
  simp only [gramForcing,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have t := mul_le_mul_of_nonneg_left
    (abs_sub ((1:Mat) i j - M.axisGram A y i j) (M.quadraticRows α.val y i j))
    (physicalWeight_pos ha y).le
  linarith only [z,q,t]

theorem SolvesBalanceStep.weighted_rows {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {α β : SmoothPotentialTriple} (e : M.SolvesBalanceStep g A α β)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    {a K : ℝ} (ha : 0 < a) (hk : 0 ≤ K) (sm : K*gain a ≤ 1/8)
    (ax : M.AxisBudget A a K) (w : M.WeightedEnergyBall a K α) (y : Resolved) (i : Fin 3) :
    (physicalWeight a y)^2 * M.rowEnergy (β.val i) y ≤ 3*(K*errorSize a/8)^2 := by
  rw [rowEnergy,(e i).2,balancedData]
  apply (mul_le_mul_of_nonneg_left (normalizer_inverse_nonexpansive hn _)
    (sq_nonneg (physicalWeight a y))).trans
  rw [dotProduct,Finset.mul_sum]
  have b (j) := pow_le_pow_left₀
    (mul_nonneg (physicalWeight_pos ha y).le (abs_nonneg _))
    (w.gram_bound h ha hk sm ax y i j) 2
  simp only [mul_pow,sq_abs] at b
  simp only [sq] at b ⊢
  apply (Finset.sum_le_sum fun j _ => b j).trans
  simp

theorem SolvesBalanceStep.weighted_positive {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {α β : SmoothPotentialTriple} (e : M.SolvesBalanceStep g A α β)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) {a K : ℝ} (ha : 0 < a) (hk : 0 ≤ K) (sm : K*gain a ≤ 1/8)
    (ax : M.AxisBudget A a K) (w : M.WeightedEnergyBall a K α) (y : Resolved) :
    (physicalWeight a y)^2 * M.positiveTotal β y ≤ 9/32*(K*errorSize a)^2 := by
  have b (i) : (physicalWeight a y)^2 * M.positiveEnergy (β.val i) y ≤
      6*(K*errorSize a/8)^2 := by
    have hi := mul_le_mul_of_nonneg_left (M.energy_window h (β.val i) y (det y) le_rfl).2
      (sq_nonneg (physicalWeight a y))
    linarith only [hi,e.weighted_rows h hn ha hk sm ax w y i]
  rw [positiveTotal,Finset.mul_sum]
  apply (Finset.sum_le_sum fun i _ => b i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

theorem SolvesBalanceStep.ball_of_negative {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {α β : SmoothPotentialTriple} (e : M.SolvesBalanceStep g A α β)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) {a K : ℝ} (ha : 0 < a) (hk : 0 ≤ K) (sm : K*gain a ≤ 1/8)
    (ax : M.AxisBudget A a K) (w : M.WeightedEnergyBall a K α) (neg : M.NegativeBudget a K β) :
    M.WeightedEnergyBall a K β := by
  intro y
  have split : M.tripleEnergy β.val y = M.positiveTotal β y + M.negativeTotal β y := by
    simp only [tripleEnergy,exactEnergy,Finset.sum_add_distrib,positiveTotal,negativeTotal]
  rw [split,mul_add]
  linarith only [e.weighted_positive h hn det ha hk sm ax w y,neg y,sq_nonneg (K*errorSize a)]


end Ricci5.Kummer.Forms.IndependentMarking
