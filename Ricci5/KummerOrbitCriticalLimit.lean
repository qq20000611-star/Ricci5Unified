import Ricci5.KummerOrbitCriticalRows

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
local instance instCriticalLimitTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R k D : ℝ} {v : OrbitSeq}

theorem RowBounded.critical (h : RowBounded M v) (r : M.Realizes p s) (det : M.densityClose)
    (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) (reg : M.ShiftRegion k (D*R^8) R) :
    Integrable (fun y => criticalWeight (R^8) y * M.variationDensity v y) flatMeasure ∧
    Integrable (fun y => rowWeight D k R y * M.projectedSquare v y) flatMeasure ∧
    (∫ y, criticalWeight (R^8) y * M.variationDensity v y ∂flatMeasure) ≤
      ∫ y, rowWeight D k R y * M.projectedSquare v y ∂flatMeasure := by
  let w := criticalWeight (R^8)
  let W := rowWeight D k R
  let E := fun n y => w y * M.tripleEnergy (v n).val y
  let F := fun n y => W y * M.tripleRowEnergy (v n).val y
  let f := fun y => W y * M.projectedSquare v y
  let e := fun y => w y * M.variationDensity v y
  have wp := rowWeight_nonneg hr hk hd
  have wc := rowWeight_cont D k hr
  have ap := pow_pos hr 8
  have ei (n) : Integrable (E n) flatMeasure :=
    ((criticalWeight_cont ap).mul (M.total_continuous r (v n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have fc (n) : Continuous (F n) := wc.mul (continuous_finsetSum _ fun i _ =>
    M.rowEnergy_cont ((v n).property i))
  have lim (y) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) :=
    (h.projected y).const_mul _
  obtain ⟨L,bd⟩ := h.bound
  have dom : Integrable (fun y => W y * L) flatMeasure :=
    (wc.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have le (n y) : ‖F n y‖ ≤ W y * L := by
    have nn : 0 ≤ M.tripleRowEnergy (v n).val y := by
      unfold tripleRowEnergy rowEnergy dotProduct
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (wp y) nn : 0 ≤ F n y)]
    exact mul_le_mul_of_nonneg_left (bd n y) (wp y)
  have conv := tendsto_integral_of_dominated_convergence (fun y => W y * L)
    (fun n => (fc n).aestronglyMeasurable) dom (fun n => Eventually.of_forall (le n))
    (Eventually.of_forall lim)
  have sm : AEStronglyMeasurable f flatMeasure := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (fc n).aestronglyMeasurable)
    (Eventually.of_forall lim)
  have fi : Integrable f flatMeasure := dom.mono' sm (Eventually.of_forall fun y =>
    le_of_tendsto (lim y).norm (Eventually.of_forall fun n => le n y))
  have c (y) : Tendsto (fun n => E n y) atTop (𝓝 (e y)) :=
    (((M.frameDensity_cont y).tendsto _).comp (h.frames (M.atlas.frame y)).limit).const_mul _
  have aux (C : ℝ) (hc : (∫ y, f y ∂flatMeasure) < C) :
      Integrable e flatMeasure ∧ (∫ y, e y ∂flatMeasure) ≤ C := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (conv.eventually (gt_mem_nhds hc))
    exact (energy_fatou (f:=fun n => E (n+N)) (fun _ => ei _)
      (fun _ y => mul_nonneg (criticalWeight_pos ap y).le (M.tripleEnergy_nonneg r _ _))
      (Eventually.of_forall fun y => (c y).comp (tendsto_add_atTop_nat N))
      (fun n => (critical_row_estimate r det hr hk hd reg (v (n+N))).trans
        (hN _ (Nat.le_add_left N n)).le)).2
  refine ⟨(aux _ (lt_add_one _)).1,fi,?_⟩
  by_contra! hlt
  obtain ⟨C,hC,upper⟩ := exists_between hlt
  exact upper.not_ge (aux C hC).2


variable {A : Mat} {K q E H : ℝ} {u : OrbitSeq}

theorem PointwiseSolution.frame_gain (sol : M.PointwiseSolution A (R^8) K q E H u)
    (hr : 0 < R) (y : Resolved) :
    M.frameDensity y (M.atlasLimit u y) ≤ (K*gain (R^8))^2 := by
  have ha := pow_pos hr 8
  have e : errorSize (R^8) = gain (R^8) * (R^8)^(5/4:ℝ) := by
    rw [errorSize,gain,←Real.rpow_add ha]; norm_num
  have w : (R^8)^(5/4:ℝ) ≤ physicalWeight (R^8) y :=
    Real.rpow_le_rpow ha.le (radius_lower ha y) (by norm_num)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (physicalWeight_pos ha y))
  apply (sol.weight y).2.trans
  rw [e,←mul_assoc,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) w 2) (sq_nonneg _)

theorem criticalRate_pos (hd : 1 ≤ D) : 0 < criticalRate D := by
  have dp := one_pos.trans_le hd
  unfold criticalRate
  positivity

theorem exteriorRate_nonneg (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) :
    0 ≤ exteriorRate D k R := by
  have dp := one_pos.trans_le hd
  unfold exteriorRate
  positivity

theorem critical_tiny (K D : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r,
      |K*gain (R^8)| ≤ 1/8 ∧ criticalRate D * (K*gain (R^8))^2 ≤ 1/4 := by
  have ct : Continuous (fun R : ℝ => K*gain (R^8)) :=
    continuous_const.mul ((continuous_id.pow 8).rpow_const (fun _ => Or.inr (by norm_num)))
  have e : K*gain ((0:ℝ)^8) = 0 := by simp [gain,Real.zero_rpow (by norm_num : (77/32:ℝ) ≠ 0)]
  have t : ∀ᶠ R : ℝ in 𝓝 0, |K*gain (R^8)| < 1/8 ∧
      criticalRate D * (K*gain (R^8))^2 < 1/4 :=
    (ct.abs.continuousAt.eventually (gt_mem_nhds (by simp only [e];norm_num))).and
      ((continuous_const.mul (ct.pow 2)).continuousAt.eventually
        (gt_mem_nhds (by simp only [Pi.mul_apply,Pi.pow_apply,e];norm_num)))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp t
  refine ⟨r,rp,?_⟩
  intro R hr
  obtain ⟨a,b⟩ := sub (show R ∈ ball (0:ℝ) r from mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1];exact hr.2))
  exact ⟨a.le,b.le⟩

end Ricci5.Kummer.Forms.IndependentMarking
