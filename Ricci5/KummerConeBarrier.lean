import Ricci5.KummerConfinement
import Ricci5.KummerCapBackground
import Ricci5.KummerFlatMetricComparison

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A lower barrier for the cone radius, uniform in the center, chart and
scale. The derivative hypothesis is used only above the barrier. -/
open Metric Set
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric

theorem cone_barrier {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : ℝ} (hm : 0 ≤ M) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {V : X → C2} {x : X} {h : ℝ},
      Continuous V → 1 ≤ radiusSq (V x) → 0 < h → h ≤ 1 →
      (∀ y ∈ ball x h, 1/4 < radiusSq (V y) →
        DifferentiableAt ℝ (fun z => Real.sqrt (radiusSq (V z))) y ∧
        ‖fderiv ℝ (fun z => Real.sqrt (radiusSq (V z))) y‖ ≤ M) →
      ∀ y ∈ ball x (θ*h), 1/4 < radiusSq (V y) := by
  let θ := 1 / (4 * (M+1))
  have ht : 0 < θ := by unfold θ; positivity
  have ht1 : θ ≤ 1 := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmt : M * θ < 1/2 := by
    unfold θ
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨θ,ht,ht1,?_⟩
  intro V x h hv hx hh hh1 hd
  let R : X → ℝ := fun z => Real.sqrt (radiusSq (V z))
  let F : X → ℝ := fun z => R z - R x
  have cR : Continuous R := (radiusSq_continuous.comp hv).sqrt
  have cF : Continuous F := cR.sub continuous_const
  have hR : 1 ≤ R x := by
    have hvx := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_one] at hvx
  have hz : ‖F x‖ = 0 := by simp [F]
  have safe (z : X) (hf : ‖F z‖ < 1/2) : 1/4 < radiusSq (V z) := by
    rw [Real.norm_eq_abs,abs_lt] at hf
    have lower : 1/2 < R z := by unfold F at hf; linarith [hf.1]
    have sq : R z ^ 2 = radiusSq (V z) := Real.sq_sqrt (radiusSq_nonneg _)
    nlinarith
  have sub : θ * h ≤ h := mul_le_of_le_one_left hh.le ht1
  have small : ‖F x‖ + M * (θ*h) < 1/2 := by
    rw [hz, zero_add, ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hm ht.le) hh1).trans_lt hmt
  have cl : IsClosed {z | z ∈ (univ : Set X) ∧ ‖F z‖ ≤ 1/2} :=
    isClosed_univ.inter (isClosed_le cF.norm continuous_const)
  have diff (z : X) (hzb : z ∈ ball x (θ*h)) (_ : z ∈ (univ : Set X))
      (hf : ‖F z‖ < 1/2) : DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ M := by
    obtain ⟨d,b⟩ := hd z (ball_subset_ball sub hzb) (safe z hf)
    have de : HasFDerivAt F (fderiv ℝ R z) z := d.hasFDerivAt.sub_const (R x)
    exact ⟨de.differentiableAt, de.fderiv.symm ▸ b⟩
  intro y hy
  exact safe y (local_confinement isOpen_univ cF.continuousOn (mem_univ x)
    (by rw [hz]; norm_num) hm (mul_pos ht hh) small cl diff y hy).2

/-- The Euclidean radius has uniform derivative bound in the product norm,
including points where one of the two complex coordinates vanishes. -/
theorem sqrt_flatNorm_bound {u : C2} (hu : 0 < flatNorm u) :
    DifferentiableAt ℝ (fun z => Real.sqrt (flatNorm z)) u ∧
    ‖fderiv ℝ (fun z => Real.sqrt (flatNorm z)) u‖ ≤ 2 := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).norm_sq
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).norm_sq
  have df := h₁.fun_add h₂
  have e : (fun z : C2 => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) = flatNorm := by
    ext z
    simp only [flatNorm, Complex.normSq_eq_norm_sq]
  rw [e] at df
  have d := df.sqrt hu.ne'
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 2)
  intro v
  have hr : 0 < Real.sqrt (flatNorm u) := Real.sqrt_pos.mpr hu
  have hu₁ : ‖u.1‖ ≤ Real.sqrt (flatNorm u) := by
    rw [Real.le_sqrt (norm_nonneg _) hu.le]
    simp only [flatNorm, Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu₂ : ‖u.2‖ ≤ Real.sqrt (flatNorm u) := by
    rw [Real.le_sqrt (norm_nonneg _) hu.le]
    simp only [flatNorm, Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h (a b : ℂ) (ha : ‖a‖ ≤ Real.sqrt (flatNorm u)) (hb : ‖b‖ ≤ ‖v‖) :
      ‖(2:ℕ) • inner ℝ a b‖ ≤ 2 * (Real.sqrt (flatNorm u) * ‖v‖) := by
    rw [two_smul, two_mul]
    have hle := (norm_inner_le_norm a b (𝕜 := ℝ)).trans
      (mul_le_mul ha hb (norm_nonneg _) hr.le)
    exact (norm_add_le _ _).trans (add_le_add hle hle)
  change ‖(1 / (2 * Real.sqrt (flatNorm u))) •
    ((2:ℕ) • inner ℝ u.1 v.1 + (2:ℕ) • inner ℝ u.2 v.2)‖ ≤ 2 * ‖v‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (h u.1 v.1 hu₁ (by rw [Prod.norm_def]; exact le_max_left _ _))
    (h u.2 v.2 hu₂ (by rw [Prod.norm_def]; exact le_max_right _ _))))
    (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

end Ricci5.Kummer.RealGeometry

