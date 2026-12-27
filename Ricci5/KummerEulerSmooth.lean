import Ricci5.KummerEulerPf

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Smoothness and full derivative of the Euler map on the regular parameter domain. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


local notation "∞" => (⊤ : ℕ∞)

theorem euler_smooth {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a) :
    ContDiffAt ℝ ∞ (eulerPoint a) x := by
  have hp : (x 0)^4 - a^4 ≠ 0 :=
    (sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha.le (by decide : (4:ℕ) ≠ 0))).ne'
  have hd : ContDiffAt ℝ ∞ (fun y : Space4 => discRoot a (y 0)) x :=
    (show ContDiffAt ℝ ∞ (fun y : Space4 => (y 0)^4 - a^4) x by fun_prop).sqrt hp
  have hc := (half_cos_pos hx).ne'
  have ht : ContDiffAt ℝ ∞ (fun y : Space4 => Real.tan (y 1/2)) x := by
    simp_rw [Real.tan_eq_sin_div_cos]
    exact (show ContDiffAt ℝ ∞ (fun y : Space4 => Real.sin (y 1/2)) x by fun_prop).div
      (by fun_prop) hc
  have ofr : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have cp : ContDiff ℝ ∞ phase := (ofr.mul contDiff_const).cexp
  have ht' : ContDiffAt ℝ ∞ (fun y : Space4 => (Real.tan (y 1/2) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ ht
  have hu : ContDiffAt ℝ ∞ (fun y : Space4 => ((discRoot a (y 0)*Real.cos (y 1/2)^2:ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd.mul
      (show ContDiffAt ℝ ∞ (fun y : Space4 => Real.cos (y 1/2)^2) x by fun_prop))
  exact (ht'.mul (cp.contDiffAt.comp _ (show ContDiffAt ℝ ∞ (fun y : Space4 => -y 2) x by fun_prop))).prodMk
    (hu.mul (cp.contDiffAt.comp _ (show ContDiffAt ℝ ∞ (fun y : Space4 => y 3 + y 2) x by fun_prop)))

theorem euler_fderiv {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (v : Space4) : fderiv ℝ (eulerPoint a) x v = eulerTangent a x v := by
  have d : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  exact (((euler_smooth ha hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 d (by simp)).unique (eulerPoint_line ha hx v)


end Ricci5.Kummer.EHBolt
