import Ricci5.KummerPencilParameter
import Ricci5.KummerPencilPolynomial

/-! # Scalar tests of the full source and its three normalized parts are smooth -/
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

set_option synthInstance.maxSize 5000
open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h : Jet (Space X)} {y z : Space X}
variable {G : Input X}
variable {J : E → Input X} {V R : E → Jet (Space X)} {e : E}
    {n : WithTop ℕ∞}
namespace Input

variable (a : Frame (Space X) ι) (y z : Space X)
    (g : ContDiffAt ℝ ∞ J e) (d : Positive (J e).base.val) (l : ContDiffAt ℝ ∞ V e)
    (b : Positive ((J e).base+V e).val)
include g d

theorem free_smooth : ContDiffAt ℝ ∞ (fun p => (J p).free a y z) e :=
  (baseline a y z).contDiffAt.comp e ((smooth_moving g d).prodMk g.snd.snd.snd.fst)

include l

theorem linear_smooth : ContDiffAt ℝ ∞ (fun p => (J p).linear a (V p) y z) e := by
  have h₁ := (operator a y z).contDiffAt.comp e ((smooth_moving g d).prodMk l)
  have h₂ := (operator a y z).contDiffAt.comp e ((smooth_rest g d).prodMk l)
  simp only [Function.comp_def] at h₁ h₂
  unfold linear
  exact h₁.sub h₂

include b

theorem high_smooth (m : ContDiffAt ℝ ∞ R e) :
    ContDiffAt ℝ ∞ (fun p => (J p).high a (R p) y z (V p)) e := by
  have h₁ := (quadratic a y z).contDiffAt.comp e ((smooth_params g l d b).prodMk m)
  simp only [Function.comp_def] at h₁
  unfold high
  exact h₁

theorem flow_smooth : ContDiffAt ℝ ∞ (fun p => (J p).flow a (V p) y z) e := by
  simp only [flow_eq]
  have h := (smooth_moving g d).prodMk ((g.fst.add l).prodMk
    ((smooth_inv g l b).prodMk g.snd.snd.snd.fst))
  exact (evaluate a y z).contDiffAt.comp e h

theorem source_smooth : ContDiffAt ℝ ∞ (fun p => (J p).source a (V p) y z) e := by
  simp only [source_eq]
  have h := (lichnerowicz a y z).contDiffAt.comp e ((smooth_rest g d).prodMk l)
  exact (h.add (flow_smooth a y z g d l b)).neg

end Input

end Ricci5.Pencil
