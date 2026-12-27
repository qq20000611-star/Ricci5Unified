import Ricci5.KummerFoliationForce
import Ricci5.KummerALEBox

/-! # Reference evaluation at exactly two spatial phase derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

variable {A T : ℝ → Spin} {s : ℝ}

def spinLine (A : ℝ → Spin) (s z : ℝ) :=
  ALE.spin A s + (z-s) • deriv (ALE.spin A) s

theorem spinLine_smooth (A : ℝ → Spin) (s : ℝ) : ContDiff ℝ ∞ (spinLine A s) := by
  unfold spinLine
  fun_prop

theorem spinLine_center (A : ℝ → Spin) (s : ℝ) :
    spinLine A s s = ALE.spin A s := by simp [spinLine]

theorem spinLine_deriv (A : ℝ → Spin) (s : ℝ) :
    HasDerivAt (spinLine A s) (deriv (ALE.spin A) s) s := by
  simpa only [spinLine,one_smul] using!
    (((hasDerivAt_id s).sub_const s).smul_const (deriv (ALE.spin A) s)).const_add (ALE.spin A s)

theorem area_smooth (l : ∀ y, ALE.regular (A y)) (d : ContDiff ℝ 2 A) :
    ContDiff ℝ 2 (ALE.area A) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    ((l z).area.of_le (by simp)).comp z d.contDiffAt

theorem line_tangent (l : ∀ y, ALE.regular (A y)) (d : ContDiff ℝ 2 A) (s : ℝ) :
    ALE.SpinRate (ALE.direction (ALE.area A) (deriv (ALE.area A)) (spinLine A s))
      (deriv (ALE.tangent A) s) s := by
  have k := ALE.tangent_rate l d s
  have a := ALE.area_rate (l s) (d.differentiable (by norm_num) s)
  have f := hasDerivAt_pi.mp ((ALE.spin_smooth l d) s).hasDerivAt
  have u := hasDerivAt_pi.mp (spinLine_deriv A s)
  have b (i : Fin 3) : HasDerivAt (fun z => ALE.area A z * spinLine A s z i)
      (deriv (ALE.area A) s * ALE.spin A s i + ALE.area A s * deriv (ALE.spin A) s i) s := by
    have e := a.fun_mul (u i)
    rwa [spinLine_center] at e
  intro i
  fin_cases i
  · have e := k 0
    simp [ALE.tangent,ALE.direction,ALE.velocity] at e ⊢
    exact (b 1).neg.congr_deriv ((a.fun_mul (f 1)).neg.unique e)
  · have e := k 1
    simp [ALE.tangent,ALE.direction,ALE.velocity] at e ⊢
    exact (b 0).congr_deriv ((a.fun_mul (f 0)).unique e)
  · exact k 2

end Ricci5.Foliation
