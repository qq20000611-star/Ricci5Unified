import Ricci5.KummerPencilInput
import Ricci5.KummerB4CovScale

/-! # Parabolic homogeneity of the full nonlinear inhomogeneity -/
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

def dilate (G : Input X) (s : ℝ) : Input X :=
  (G.base.dilate s,G.fixed.dilate s,G.shift.dilate s,s^2 • G.dt,
    s^2 • G.twist,s • G.motion,s^2 • G.slope)

variable (G : Input X) (a : Frame (Space X) ι) (h : Jet (Space X)) (s : ℝ)
omit [FiniteDimensional ℝ X] in
theorem dilate_inv : (G.dilate s).inv (h.dilate s) = G.inv h := rfl

theorem dilate_flow (y z : Space X) :
    (G.dilate s).flow a (h.dilate s) y z = s^2 * G.flow a h y z := by
  rw [flow_eq,flow_eq,←Shift.dilate_operator G.shift s]
  simp only [smul_zero,Jet.dilate_add]
  rfl

theorem dilate_source (y z : Space X) :
    (G.dilate s).source a (h.dilate s) y z = s^2 * G.source a h y z := by
  rw [source_eq,source_eq,dilate_flow,←show G.fixed.dilate s = (G.dilate s).fixed from rfl,
    dilate_lich]
  change -(s^2 * lich a G.fixed G.ref h y z + _) = _
  ring

theorem scaled : (G.dilate s).source a (h.dilate s) = s^2 • G.source a h := by
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousLinearMap.ext
  intro z
  exact dilate_source G a h s y z

end Input

end Ricci5.Pencil
