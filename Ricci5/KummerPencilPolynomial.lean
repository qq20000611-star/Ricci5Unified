import Ricci5.KummerPencilExpansion
import Ricci5.KummerB4SmoothBase
import Ricci5.KummerB4HigherBounds

/-! # Smooth dependence of all parts of the source before inversion -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 5000
open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}
variable {G : Input X}

namespace Input

variable (a : Frame (Space X) ι) (y z : Space X)

theorem baseline : ContDiff ℝ ∞ (fun w : Base X × Form (Space X) =>
    Base.baseline a y z w.1 w.2) := by
  unfold Base.baseline Base.evaluate
  fun_prop

theorem operator : ContDiff ℝ ∞ (fun w : Base X × Jet (Space X) =>
    Base.action a y z w.1 (w.2,0)) := by fun_prop

theorem quadratic : ContDiff ℝ ∞ (fun w : (Base X × Form (Space X) × Sharp (Space X)) ×
    Jet (Space X) => Base.quadTerm a y z w.1 w.2) := by
  unfold Base.quadTerm
  fun_prop

theorem lichnerowicz : ContDiff ℝ ∞ (fun w : Base X × Jet (Space X) =>
    lich a w.1.metric w.1.sharp w.2 y z) := by fun_prop

theorem evaluate : ContDiff ℝ ∞ (fun w : Base X × Jet (Space X) × Sharp (Space X) ×
    Form (Space X) => Base.evaluate a y z w.1 w.2.1 w.2.2.1 w.2.2.2) := by
  unfold Base.evaluate
  fun_prop

end Input

end Ricci5.Pencil
