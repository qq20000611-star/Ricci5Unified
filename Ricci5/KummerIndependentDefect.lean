import Ricci5.KummerCoreArithmetic
import Ricci5.KummerHarmonicProjection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global, physical-size estimates on the independent family. The support
of each error permits the gain R^(5/4) on the whole compact surface. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
open FibreWeight
open Gram.Nonlinear

def shellCeiling (C : ℝ) := Real.sqrt (Real.sqrt (Real.sqrt (C / Real.pi)))

theorem shell_bound {M : IndependentMarking} {p u : Periods} {s : Tip → Bool}
    {R C : ℝ} (hr : 0 < R) (h : M.Realizes (relativePeriod (R^8) p u) s)
    (b : Tip) (hm : magnitude (p b+u b) ≤ C) :
    (M.tip b).scale.S ≤ R^2 * shellCeiling C := by
  rw [(M.ratios hr h b).2]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right hm Real.pi_pos.le)))) (sq_nonneg _)

private theorem shell_error (P : BackgroundScale) (hs : P.S^4 = P.a)
    {R D : ℝ} (hD : P.S ≤ R^2 * D) (y : Resolved) :
    |P.relativeDensity y - 1| ≤ (D^14 * cutoffDerivativeBound / 2) * R^28 := by
  have ht := P.hS
  refine (P.uniform_relativeDensity y).trans ?_
  rw [←hs]
  calc
    _ = P.S^14 * cutoffDerivativeBound / 2 := by field_simp
    _ ≤ (R^2*D)^14 * cutoffDerivativeBound / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hD 14)
        cutoffDerivativeBound_spec.1) (by norm_num)
    _ = _ := by ring

private theorem shell_weight (P : BackgroundScale) {R D : ℝ}
    (hr : R ∈ Ioc (0:ℝ) 1) (hD : P.S ≤ R^2*D)
    (y : Resolved) (hne : P.relativeDensity y ≠ 1) :
    radiusAt (R^8) y ^ (5/4:ℝ) ≤ (1+(2*D)^2)^(5/16:ℝ) * R^(5/4:ℝ) := by
  have he : y ∉ exterior P.S := fun hy => hne (P.relativeDensity_exterior hy)
  unfold exterior at he
  simp only [mem_ofPred_eq,not_forall,not_not] at he
  obtain ⟨b,hb⟩ := he
  have eq := base_near b (q:=blowdown y) (hb.1.trans (by core_bound))
  have le : base (blowdown y) ≤ 2*P.S := eq.trans_le hb.2
  have a : (R^8)^4 ≤ R^4 := by
    rw [←pow_mul]
    exact pow_le_pow_of_le_one hr.1.le hr.2 (by decide)
  have bnd : fourth (R^8) y ≤ (1+(2*D)^2)*R^4 := by
    refine (add_le_add a (pow_le_pow_left₀ (base_nonneg _)
      (le.trans (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 2))) 2)).trans_eq ?_
    ring
  have pos := hr.1
  rw [radius_pow (by positivity : 0 < R^8),show (5/4:ℝ)/4=5/16 by norm_num]
  refine (Real.rpow_le_rpow (fourth_pos (by positivity : 0 < R^8) y).le bnd
    (by norm_num : (0:ℝ) ≤ 5/16)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul pos.le]
  norm_num

theorem determinant_error (C : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Periods) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ y : Resolved,
      let d := (M.wedgeDensity y).det
      0 < d ∧ |d-1| ≤ H*R^28 ∧
        radiusAt (R^8) y ^ (5/4:ℝ) * |d-1| ≤ H*(R^8)^(117/32:ℝ) := by
  let D := shellCeiling C
  let L := D^14 * cutoffDerivativeBound / 2
  let A := (1+(2*D)^2)^(5/16:ℝ)
  let H := max 1 (max L (A*L))
  have lh : L ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have ah : A*L ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < H := one_pos.trans_le (le_max_left _ _)
  refine ⟨H,hp,?_⟩
  intro R hr p u s M h hm y
  obtain ⟨b,hb⟩ := M.density_model h y
  let P := (M.tip b).scale
  have hs := shell_bound hr.1 h b (hm b)
  have e := shell_error P (h b).2.2.1 hs y
  dsimp only
  rw [hb,raw_det _ (realizes_pos h b)]
  have rp := hr.1
  refine ⟨P.relativeDensity_positive _,e.trans (mul_le_mul_of_nonneg_right lh (by positivity)),?_⟩
  by_cases eq : P.relativeDensity y = 1
  · change _ * |P.relativeDensity y - 1| ≤ _
    rw [eq,sub_self,abs_zero,mul_zero]
    positivity
  have hw : R^(5/4:ℝ) * R^28 = (R^8)^(117/32:ℝ) := by
    rw [←Real.rpow_natCast_mul rp.le,←Real.rpow_natCast R 28,←Real.rpow_add rp]
    norm_num
  calc
    _ ≤ (A * R^(5/4:ℝ)) * (L * R^28) :=
      mul_le_mul (shell_weight P hr hs y eq) e (abs_nonneg _) (by unfold A; positivity)
    _ = A*L*(R^(5/4:ℝ)*R^28) := by ring
    _ ≤ _ := by rw [hw]; exact mul_le_mul_of_nonneg_right ah (by positivity)

end Ricci5.Kummer.Forms.IndependentMarking
