import Ricci5.KummerLocalizedMonge
import Ricci5.KummerMetricMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A change of local Kähler potential up to a constant identifies
the full two-forms. Their Pfaffian ratio is independent of the common
holomorphic area coefficient, including in the exceptional charts. -/
noncomputable section
open Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Forms RadialHodge MetricRigidity

theorem baseForm_change_of_potentials (P Q : BackgroundScale)
    {f : Resolved → ℝ} {y : Resolved} (F : SurfaceFrame y) {c : ℝ}
    (e : inCoordinates F f =ᶠ[𝓝 F.parameter.val] fun z =>
      Q.potential F.index z - P.potential F.index z - c) :
    baseForm P F + exactKahlerChart F f = baseForm Q F := by
  let u := Q.potential F.index
  let v := P.potential F.index
  let p := F.parameter.val
  have su : ContDiff ℝ (⊤ : ℕ∞) u := Q.potential_smooth _
  have sv : ContDiff ℝ (⊤ : ℕ∞) v := P.potential_smooth _
  have df : fderiv ℝ (fun z => u z - v z - c) = fderiv ℝ u - fderiv ℝ v := by
    funext z
    rw [fderiv_sub_const, fderiv_fun_sub (su.differentiable (by simp) z)
      (sv.differentiable (by simp) z)]
    rfl
  have diff (w : C2 → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
      DifferentiableAt ℝ (fderiv ℝ w) p :=
    (hw.contDiffAt.fderiv_right (m:=1)
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => u z - v z - c) p :=
    (su.contDiffAt.sub sv.contDiffAt).sub contDiffAt_const
  unfold exactKahlerChart
  rw [ddc_eval_germ e]
  change dOne (dc v) p + dOne (dc (fun z => u z - v z - c)) p = dOne (dc u) p
  apply ContinuousAlternatingMap.ext
  intro w
  rw [show w = ![w 0,w 1] by funext i; fin_cases i <;> rfl,
    ContinuousAlternatingMap.add_apply, ddc_at sv.contDiffAt, ddc_at h,
    ddc_at su.contDiffAt, df, fderiv_sub (diff u su) (diff v sv)]
  simp only [_root_.sub_apply]
  ring

theorem monge_density_of_potentials (P Q : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y)
    (hp : y ∈ F.index.active P.S) (hq : y ∈ F.index.active Q.S) {c : ℝ}
    (e : inCoordinates F f =ᶠ[𝓝 F.parameter.val] fun z =>
      Q.potential F.index z - P.potential F.index z - c) :
    mongeDensity P f 1 y = Q.relativeDensity y / P.relativeDensity y := by
  have dp := P.determinant_relative_to_area F.index F.parameter (F.at_point.symm ▸ hp)
  have dq := Q.determinant_relative_to_area F.index F.parameter (F.at_point.symm ▸ hq)
  rw [F.at_point] at dp dq
  rw [mongeDensity_in_frame P hf 1 F hp, densityInFrame, one_smul,
    baseForm_change_of_potentials P Q F e, baseForm_pf, baseForm_pf]
  apply (div_eq_div_iff (Wirtinger.chart_hessian_det_pos P F.index F.parameter).ne'
    (P.relativeDensity_positive y).ne').mpr
  rw [dp,dq]
  ring

end Ricci5.Kummer.RealGeometry
