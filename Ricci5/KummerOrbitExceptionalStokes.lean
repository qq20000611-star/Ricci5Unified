import Ricci5.KummerOrbitExceptionalLimit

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

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

theorem energy_majorant {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ → E → ℝ} {B : ℝ}
    (nonneg : ∀ n y, 0 ≤ r n y) (hi : ∀ n, Integrable (r n) μ)
    (bound : ∀ n, (∫ y, r n y ∂μ) ≤ (1/64)^n * B) :
    ∃ b : E → ℝ, Integrable b μ ∧
      ∀ᵐ y ∂μ, ∀ n : ℕ, 4^n * r n y ≤ b y := by
  let g (n : ℕ) (y : E) := ENNReal.ofReal (4^n * r n y)
  have gm (n) : AEMeasurable (g n) μ :=
    ((hi n).const_mul _).aemeasurable.ennreal_ofReal
  have nn (n : ℕ) (y) : 0 ≤ 4^n * r n y := mul_nonneg (by positivity) (nonneg n y)
  have sm : Summable (fun n => ∫ y, 4^n * r n y ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (nn n)) _
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4*(1/64)) (by norm_num)).mul_right B)
    intro n
    rw [integral_const_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound n) (by positivity)
  let S (y) := ∑' n, g n y
  have ms : AEMeasurable S μ := AEMeasurable.tsum gm
  have lt : (∫⁻ y, S y ∂μ) ≠ ⊤ := by
    unfold S
    rw [lintegral_tsum gm]
    have eq (n) : ∫⁻ y, g n y ∂μ = ENNReal.ofReal (∫ y, 4^n * r n y ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal ((hi n).const_mul _) (Eventually.of_forall (nn n))).symm
    simp_rw [eq]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (nn n)) sm]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun y => (S y).toReal,integrable_toReal_of_lintegral_ne_top ms lt,?_⟩
  filter_upwards [ae_lt_top' ms lt] with y hy
  intro n
  rw [←ENNReal.toReal_ofReal (nn n y)]
  exact ENNReal.toReal_mono hy.ne (ENNReal.le_tsum (f:=fun i => g i y) n)

theorem stokes_with_increments {r f : ℕ → Resolved → ℝ} {v e : Resolved → ℝ}
    {B : ℝ} (nonneg : ∀ n y, 0 ≤ r n y) (hi : ∀ n, Integrable (r n) flatMeasure)
    (bound : ∀ n, (∫ y, r n y ∂flatMeasure) ≤ (1/64)^n * B)
    (en : ∀ y, 0 ≤ e y) (ei : Integrable e flatMeasure)
    (hc : ∀ n, Continuous (f n)) (hz : ∀ n, (∫ y, f n y ∂flatMeasure) = 0)
    (diff : ∀ n y, (f (n+1) y - f n y)^2 ≤ r n y * e y)
    (hl : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => f n y) atTop (𝓝 (v y))) :
    Integrable v flatMeasure ∧ (∫ y, v y ∂flatMeasure) = 0 := by
  obtain ⟨b,ib,bnd⟩ := energy_majorant nonneg hi bound
  let D := fun y => |f 0 y| + 2*(b y + e y)
  have idom : Integrable D flatMeasure := ((hc 0).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).abs.add ((ib.add ei).const_mul 2)
  have dom (n : ℕ) : ∀ᵐ y ∂flatMeasure, ‖f n y‖ ≤ D y := by
    filter_upwards [bnd] with y hy
    have bp : 0 ≤ b y := (mul_nonneg (by norm_num) (nonneg 0 y)).trans (hy 0)
    have ep := en y
    have step (k : ℕ) : |f (k+1) y - f k y| * 2^k ≤ b y + e y := by
      apply le_of_sq_le_sq _ (add_nonneg bp ep)
      rw [mul_pow,sq_abs,←pow_mul,mul_comm k, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
      have m := mul_le_mul_of_nonneg_right (diff k y) (by positivity : (0:ℝ) ≤ 4^k)
      have z := mul_le_mul_of_nonneg_right (hy k) ep
      nlinarith only [m,z,sq_nonneg (b y - e y),sq_nonneg (b y + e y)]
    have aux (k : ℕ) : |f k y| + 2*(b y+e y)/2^k ≤ D y := by
      induction k with
      | zero => simp [D]
      | succ k ih =>
        have s := (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr (step k)
        have l := abs_add_le (f (k+1) y - f k y) (f k y)
        rw [sub_add_cancel] at l
        rw [pow_succ,show 2*(b y+e y)/(2^k*2) = (b y+e y)/2^k by ring]
        rw [mul_div_assoc] at ih
        linarith
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (by positivity)).trans (aux n)
  have hm (n) : AEStronglyMeasurable (f n) flatMeasure := (hc n).aestronglyMeasurable
  refine ⟨idom.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,?_⟩
  · filter_upwards [hl,ae_all_iff.mpr dom] with y hy hd
    exact le_of_tendsto hy.norm (Eventually.of_forall hd)
  · have t := tendsto_integral_of_dominated_convergence D hm idom dom hl
    simp_rw [hz] at t
    exact tendsto_nhds_unique t tendsto_const_nhds

end Ricci5.Kummer.Forms.IndependentMarking
