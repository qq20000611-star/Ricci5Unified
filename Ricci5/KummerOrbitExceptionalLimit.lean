import Ricci5.KummerOrbitExceptionalOrbit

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
variable {p : Labels} {s : Tip → Bool}

theorem residual_ae_zero {r : ℕ → Resolved → ℝ} {B : ℝ}
    (nonneg : ∀ n y, 0 ≤ r n y) (hi : ∀ n, Integrable (r n) flatMeasure)
    (bound : ∀ n, (∫ y, r n y ∂flatMeasure) ≤ (1/64)^n * B) :
    ∀ᵐ y ∂flatMeasure, Tendsto (fun n => r n y) atTop (𝓝 0) := by
  have sm : Summable (fun n => ∫ y, r n y ∂flatMeasure) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (nonneg n)) bound
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).mul_right B)
  let g (n : ℕ) (y : Resolved) := ENNReal.ofReal (r n y)
  have gm (n) : AEMeasurable (g n) flatMeasure := (hi n).aemeasurable.ennreal_ofReal
  have top : ∀ᵐ y ∂flatMeasure, (∑' n, g n y) < ⊤ := by
    apply ae_lt_top' (AEMeasurable.tsum gm)
    rw [lintegral_tsum gm]
    have eq (n) : ∫⁻ y, g n y ∂flatMeasure = ENNReal.ofReal (∫ y, r n y ∂flatMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (nonneg n))).symm
    simp_rw [eq]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (nonneg n)) sm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [top] with y hy
  have t := (ENNReal.summable_toReal hy.ne).tendsto_atTop_zero
  simpa only [g,ENNReal.toReal_ofReal (nonneg _ _)] using t

theorem rows_limit_of_residual {b : Tip} {w : ℕ → RealCovector} {y : Resolved} {X : Two}
    {G : Mat} (hn : A * G * Aᵀ = 1)
    (cv : Tendsto (fun n => exactTest (w n) (M.atlas.frame y).index
      (M.atlas.frame y).parameter.val) atTop (𝓝 X))
    (zero : Tendsto (fun n => M.seedResidual A u b (w n) y) atTop (𝓝 0)) :
    let F := M.atlas.frame y
    ∀ j, framePair F (M.exceptionalSeed b F.index F.parameter.val + X)
      (M.limitTriple A u F j) = M.seedMoment A u b j := by
  intro F
  let v := M.seedMoment A u b
  let d := fun n => M.pairedDerivative (w n) y - M.representativeData A u b v (w n) y
  have td : Tendsto d atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have t : Tendsto (fun n => |d n j|) atTop (𝓝 0) := by
      have ts := zero.sqrt
      rw [Real.sqrt_zero] at ts
      refine squeeze_zero (fun n => abs_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) ts
      rw [sq_abs,sq]
      exact Finset.single_le_sum (f:=fun k => d n k * d n k)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using t)
  have ra : A * A⁻¹ = 1 := by
    have r : A * (G * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
    rw [Matrix.inv_eq_right_inv r,r]
  have e (n) : M.limitRows A u (M.exceptionalSeed b + exactTest (w n)) y = v + A *ᵥ d n := by
    unfold d
    rw [rows_expand,representativeData,mulVec_sub,mulVec_mulVec,ra,one_mulVec]
    abel
  intro j
  have tv : Tendsto (fun n => v j + (A *ᵥ d n) j) atTop (𝓝 (v j)) := by
    have tj : Tendsto (fun n => (A *ᵥ d n) j) atTop (𝓝 ((A *ᵥ (0:Period)) j)) :=
      tendsto_finsetSum Finset.univ fun k _ => (tendsto_pi_nhds.mp td k).const_mul (A j k)
    simpa using tj.const_add (v j)
  apply tendsto_nhds_unique (framePair_limit F
    ((tendsto_const_nhds (x:=M.exceptionalSeed b F.index F.parameter.val)).add cv)
      (tendsto_const_nhds (x:=M.limitTriple A u F j)))
  exact tv.congr (fun n => (congrFun (e n) j).symm)

end Ricci5.Kummer.Forms.IndependentMarking
