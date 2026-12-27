import Ricci5.KummerCompactInverse
import Ricci5.KummerSchauderEquation
import Ricci5.KummerCapRealBackground
import Ricci5.KummerUniformCoercivity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Small backgrounds agree with the fixed unit Eguchi–Hanson metric on
the whole closed cap ball. The threshold is selected before the center,
the tip and the affine side, as is the bound on the inverse matrix. -/
noncomputable section
open Metric Set
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart Schauder
open Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem cap_ball_gram {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {P : BackgroundScale} {z : C2}, SmallScale P ε →
      ‖coord z‖ ≤ δ⁻¹ → ∀ (b : Tip) (s : Bool),
      EqOn ((SchauderPatch.cap b s z).metric P) (gram 1) (closedBall (coord z) δ) := by
  have hc := isCompact_closedBall (0:E) (δ + δ⁻¹)
  obtain ⟨M,bound⟩ := hc.exists_bound_of_continuousOn
    (radiusSq_continuous.comp coord.symm.continuous).continuousOn
  let L := max δ M
  have pos : 0 < L := hd.trans_le (le_max_left _ _)
  refine ⟨1/L,by positivity,?_⟩
  intro P z small hz b s x hx
  have mem : x ∈ closedBall (0:E) (δ + δ⁻¹) := by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_norm_sub_add x (coord z)).trans (add_le_add ?_ hz)
    exact mem_closedBall_iff_norm.mp hx
  have ub : radiusSq (coord.symm x) ≤ L :=
    (le_abs_self _).trans ((bound x mem).trans (le_max_right _ _))
  have sep : P.a^2 / P.S * radiusSq (coord.symm x) < 1 :=
    (mul_le_mul_of_nonneg_left ub (div_nonneg (sq_nonneg _) P.hS.le)).trans_lt
      ((lt_div_iff₀ pos).mp small.2.2)
  rw [div_mul_eq_mul_div,div_lt_one P.hS] at sep
  exact CapBlowup.background_eq P sep

theorem cap_center_inverse {δ : ℝ} (hd : 0 < δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {P : BackgroundScale} {z : C2}, SmallScale P ε →
      ‖coord z‖ ≤ δ⁻¹ → ∀ (b : Tip) (s : Bool) (i j : I),
      |((SchauderPatch.cap b s z).metric P (coord z))⁻¹ i j| ≤ K := by
  obtain ⟨ε,he,eq⟩ := cap_ball_gram hd
  obtain ⟨K,hK,inv⟩ := compact_inverse (m:=gram 1) (isCompact_closedBall (0:E) δ⁻¹)
    (fun x _ => gram_positive one_pos x) (fun i j => (gram_smooth one_pos i j).continuous.continuousOn)
  refine ⟨ε,K,he,hK,?_⟩
  intro P z small hz b s i j
  rw [eq small hz b s (mem_closedBall_self hd.le)]
  exact inv _ (mem_closedBall_zero_iff.mpr hz) i j

end Ricci5.Kummer.RealGeometry
