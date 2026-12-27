import Ricci5.KummerPencilInput

/-! # Symmetry, linear cancellation and identification of the moving-gauge equation -/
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

variable (a : Frame (Space X) ι)

theorem symmetric (m : G.Valid h) (y z : Space X) : G.source a h y z = G.source a h z y := by
  have k := G.shift.split_metric m.shear m.total
  simp only [source,neg_apply,add_apply,lap_sym a m.sym y z]
  have r : G.flow a h y z = G.flow a h z y := by
    simp only [flow,add_apply,modifiedForm_apply,modified_sym a k _ _ y z]
    exact congrArg (· + _) (Shift.evolution_sym m.total.toSym m.time G.twist G.motion G.slope y z)
  rw [r]

theorem formula (G : Input X) (h : Jet (Space X)) (dt : Form (Space X)) (y z : Space X) :
    dt y z - lich a G.fixed G.ref h y z - G.source a h y z =
    G.shift.operator a 1 G.base G.ref (G.base+h) (G.inv h) (G.dt+dt)
      G.twist G.motion G.slope 0 0 y z := by
  rw [source_eq,flow_eq,Shift.operator,Shift.operator,Shift.evolution,Shift.evolution,
    add_apply,add_apply]
  ring

theorem zero_iff (G : Input X) (h : Jet (Space X)) (dt : Form (Space X)) (y z : Space X) :
    dt y z - lich a G.fixed G.ref h y z = G.source a h y z ↔
    G.shift.operator a 1 G.base G.ref (G.base+h) (G.inv h) (G.dt+dt)
      G.twist G.motion G.slope 0 0 y z = 0 := by
  rw [←formula,sub_eq_zero]

end Input

end Ricci5.Pencil
