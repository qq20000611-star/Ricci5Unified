import Ricci5.KummerEnergyContraction

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Vanishing energy separates smooth potentials in the same Coulomb gauge. -/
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


theorem energyGap_nonneg (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (b a : SmoothPotentialTriple) : 0 ≤ M.energyGap b a :=
  integral_nonneg fun y => M.tripleEnergy_nonneg h _ y

theorem paired_eq_of_energyGap (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {b a : SmoothPotentialTriple}
    (hz : M.energyGap b a ≤ 0) (i : Fin 3) :
    M.pairedDerivative (b.val i) = M.pairedDerivative (a.val i) := by
  let d := b.val - a.val
  have nn (y : Resolved) (k : Fin 3) : 0 ≤ M.rowEnergy (d k) y :=
    by unfold rowEnergy dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have rn (y : Resolved) : 0 ≤ M.tripleRowEnergy d y := Finset.sum_nonneg fun k _ => nn y k
  have ct : Continuous (M.tripleRowEnergy d) := M.rowGap_cont b a
  have ir : Integrable (M.tripleRowEnergy d) flatMeasure :=
    ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z : (∫ y, M.tripleRowEnergy d y ∂flatMeasure) = 0 := by
    refine le_antisymm (le_trans ?_ hz) (integral_nonneg rn)
    apply integral_mono ir (M.energyGap_integrable h b a)
    intro y
    apply Finset.sum_le_sum
    intro k _
    exact (M.energy_window h (d k) y (det y) le_rfl).1.trans
      (le_add_of_nonneg_right (M.energy_signs h (d k) y).2)
  have all := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg rn ir).mp z) ct continuous_const
  apply sub_eq_zero.mp
  rw [← M.pairedDerivative_sub (b.property i) (a.property i)]
  funext y j
  change M.pairedDerivative (d i) y j = 0
  have iz : M.rowEnergy (d i) y ≤ 0 :=
    (Finset.single_le_sum (f:=fun k => M.rowEnergy (d k) y)
      (fun k _ => nn y k) (Finset.mem_univ i)).trans (congrFun all y).le
  let w := M.pairedDerivative (d i) y
  have jz : w j * w j ≤ 0 :=
    (Finset.single_le_sum (f:=fun k => w k * w k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)).trans iz
  exact mul_self_eq_zero.mp (le_antisymm jz (mul_self_nonneg _))

theorem coulomb_eq_of_energyGap (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (det : M.densityClose)
    {g : GaugeMetric} {b a : SmoothPotentialTriple}
    (cb : ∀ i, M.weightedCodifferential g (b.val i) = 0)
    (ca : ∀ i, M.weightedCodifferential g (a.val i) = 0)
    (hz : M.energyGap b a ≤ 0) : b = a := by
  apply Subtype.ext
  funext i
  have eq := M.paired_eq_of_energyGap h det hz i
  exact (M.augmented_unique h hp g (b.property i) (a.property i) (v:=0) (w:=0)
    ((M.scalarEquation_iff h g (b.property i) 0 0).mpr (by simp [cb i])) rfl
    ((M.scalarEquation_iff h g (a.property i) 0 0).mpr (by simp [ca i])) (by rw [eq])).1

theorem SolvesBalanceStep.small_unique {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {a b : SmoothPotentialTriple} (ea : M.SolvesBalanceStep g A a a)
    (eb : M.SolvesBalanceStep g A b b) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) {t : ℝ} (ht : 4*t^2 < 1)
    (ha : ∀ y, M.tripleEnergy a.val y ≤ t^2) (hb : ∀ y, M.tripleEnergy b.val y ≤ t^2) :
    a = b := by
  apply M.coulomb_eq_of_energyGap h hp det (g:=g) (fun i => (ea i).1) (fun i => (eb i).1)
  by_contra! pos
  exact (eb.energy_contraction ea h hn det hb ha).not_gt (mul_lt_of_lt_one_left pos ht)

theorem iterate_energy_bound (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple}
    (step : ∀ a, M.SolvesBalanceStep g A a (T a))
    {t : ℝ} (b a : SmoothPotentialTriple) (n : ℕ)
    (small : ∀ k < n, ∀ y, M.tripleEnergy (T^[k] a).val y ≤ t^2 ∧
      M.tripleEnergy (T^[k] b).val y ≤ t^2) :
    M.energyGap (T^[n] b) (T^[n] a) ≤ (4*t^2)^n * M.energyGap b a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact ((step _).energy_contraction (step _) h hn det
      (fun y => (small n n.lt_succ_self y).1) (fun y => (small n n.lt_succ_self y).2)).trans
      (mul_le_mul_of_nonneg_left (ih fun k hk => small k (Nat.lt_succ_of_lt hk)) (by positivity))


end Ricci5.Kummer.Forms.IndependentMarking
