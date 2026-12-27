import Ricci5.KummerPencilSound
import Ricci5.KummerB4Linear

/-! # Symmetry of the source in the two covariant variables -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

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

variable (e : G.Valid h) (a : Frame (Space X) ι)
include e

theorem flow_sym (x y : Space X) : G.flow a h x y = G.flow a h y x := by
  change Shift.evolution _ _ _ _ _ x y + modified _ _ _ _ _ x y =
    Shift.evolution _ _ _ _ _ y x + modified _ _ _ _ _ y x
  rw [modified_sym a (G.shift.split_metric e.shear e.total) _ _ x y]
  simp only [Shift.evolution,e.total.first,e.total.base,e.time]
  ring

theorem sym (x y : Space X) : G.source a h x y = G.source a h y x := by
  have k : rough a G.fixed G.ref h x y = rough a G.fixed G.ref h y x := by
    apply Finset.sum_congr rfl
    intro i _
    exact e.sym.hess_sym _ _ _ _ _ _
  rw [source_eq,source_eq,flow_sym e a x y,lich,lich,k]
  ring

end Input

end Ricci5.Pencil
