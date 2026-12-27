import Ricci5.KummerRibbonFree
import Ricci5.KummerFoliationCore
import Ricci5.KummerMarkRegular

/-! # Joint regularity of the radial coframe above a positive period -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b m t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem coframe (h : 0 < b) (x : Space4) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => ALE.E z.1 z.2 i j) (b,x) := by
  simp only [ALE.E_entry]
  have k : ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => ALE.forms z.2 i j) (b,x) :=
    (ALE.forms_smooth i j).contDiffAt.comp _ contDiffAt_snd
  apply ContDiffAt.mul _ k
  fin_cases i <;> simp [ALE.weight,ALE.rad] <;> fun_prop (disch := positivity)

theorem metric (h : 0 < b) (x : Space4) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => Spatial.raw z.1 z.2) (b,x) := by
  change ContDiffAt ℝ ∞ (Spatial.form ∘ (fun z : ℝ × Space4 => ALE.sym z.1 z.2)) (b,x)
  apply Spatial.smooth
  intro i j
  simp only [ALE.sym,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum fun k _ => (coframe h x k i).mul (coframe h x k j)

theorem velocity (h : 0 < b) (m : x ∈ chart 0) (v : Spin) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × Space4) × Spin => ALE.beta z.1.1 z.2 z.1.2) ((b,x),v) := by
  have e := (Real.sin_pos_of_mem_Ioo m.2).ne'
  unfold ALE.beta
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [ALE.rates,ALE.turn,ALE.rad_sq] <;>
    fun_prop (disch := first | assumption | positivity)

end Ricci5.Meridian
