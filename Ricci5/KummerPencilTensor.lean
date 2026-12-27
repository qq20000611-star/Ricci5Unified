import Ricci5.KummerPencilSmooth
import Ricci5.KummerPencilTransport
import Ricci5.KummerMarkComponents

/-! # Smoothness in the finite-dimensional space of symmetric tensor coefficients -/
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
variable {J : E → Input X} {V R : E → Jet (Space X)} {e : E}
    {n : WithTop ℕ∞}
namespace Input

theorem tensor (a : Frame (Space X) ι)
    (m : ContDiffAt ℝ ∞ J e) (d : Positive (J e).base.val) (l : ContDiffAt ℝ ∞ V e)
    (k : Positive ((J e).base+V e).val) :
    ContDiffAt ℝ ∞ (fun p => (J p).source a (V p)) e :=
  Mark.linear_smooth fun y => Mark.linear_smooth fun z => source_smooth a y z m d l k

end Input

end Ricci5.Pencil
