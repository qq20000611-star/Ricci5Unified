import Ricci5.KummerParametricMetric
import Ricci5.EguchiHansonRealGram

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Vary the Eguchi--Hanson scale in fixed real affine coordinates.
The argument uses the polynomial fibre square and therefore includes
the whole exceptional curve. The chart centre is an independent label. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric EHMaximum EHMaximum.RealChart Schauder

theorem cap_parameter_pair {w : ℝ × C2} (hw : 0 < w.1) (u v : C2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × C2 => realPair (frame z.1 z.2) u v) w := by
  have H : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × C2 => z.1 ^ 4 + fibreSquare z.2) := by
    unfold fibreSquare
    fun_prop
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × C2 => Q z.1 z.2) w :=
    H.contDiffAt.sqrt (add_pos_of_pos_of_nonneg (pow_pos hw 4) (fibreSquare_nonneg w.2)).ne'
  have hc : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hr : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  refine Complex.reCLM.contDiff.contDiffAt.comp
    (f:=fun z : ℝ × C2 => (frame z.1 z.2).pair u v) w ?_
  change ContDiffAt ℝ _ (fun z : ℝ × C2 =>
    ((Q z.1 z.2 / (CapMetric.weight z.2.1)^2 : ℝ) : ℂ)*star u.1*v.1 +
    ((1/(4*Q z.1 z.2) : ℝ) : ℂ)*star (vertical z.2 u)*vertical z.2 v) w
  unfold vertical coefficient
  fun_prop (disch := first | exact pow_ne_zero 2 (CapMetric.weight_pos _).ne' |
    exact mul_ne_zero (by norm_num : (4:ℝ)≠0) (Q_pos hw _).ne')

theorem gram_joint_smooth {z : ℝ × E} (hz : 0 < z.1) (i j : I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × E => gram p.1 p.2 i j) z := by
  have sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (p.1,coord.symm p.2)) z :=
    contDiffAt_fst.prodMk (coord.symm.contDiff.contDiffAt.comp z contDiffAt_snd)
  have res := (cap_parameter_pair (w:=(z.1,coord.symm z.2)) hz
    (coord.symm (ax i)) (coord.symm (ax j))).comp (f:=fun p : ℝ × E => (p.1,coord.symm p.2)) z sm
  exact res

theorem cap_parameter_box {δ : ℝ} (_hd : 0 < δ) :
    SmoothMetricBox (closedBall (0:E) δ⁻¹) id 1 (1/2) δ (fun w : ℝ × E => gram w.1) := by
  have pos (z : (ℝ × E) × E) (hz : z ∈ chartCylinder (closedBall (0:E) δ⁻¹) id 1 (1/2) δ) :
      0 < z.1.1 := by
    have h := mem_closedBall.mp hz.1
    rw [Real.dist_eq,abs_le] at h
    linarith [h.1]
  refine ⟨isCompact_closedBall _ _,continuous_id,by norm_num,?_,?_⟩
  · intro z hz i j
    have sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (ℝ × E) × E => (p.1.1,p.2)) z :=
      (contDiffAt_fst.comp z contDiffAt_fst).prodMk contDiffAt_snd
    have res := (gram_joint_smooth (z:=(z.1.1,z.2)) (pos z hz) i j).comp
      (f:=fun p : (ℝ × E) × E => (p.1.1,p.2)) z sm
    exact res
  · intro z hz
    exact gram_positive (pos z hz) _

end Ricci5.Kummer.RealGeometry

