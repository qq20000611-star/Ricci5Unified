import Ricci5.KummerPencilTensor

/-! # Smooth dependence of a complete tensor source on the phase jet and correction jet -/
set_option maxHeartbeats 900000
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
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

namespace Sheet

abbrev Point (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (Stroke × X) × Jet (Space X)

def point (H : Sheet X) (a : Frame (Space X) ι) (p : Point X) :=
  (H.input p.1.1 p.1.2).source a p.2

theorem smooth_point (a : Frame (Space X) ι) {p : Point X}
    (k : H.Sound p.1.1.value p.1.2) (m : Positive (H.back p.1.1 p.1.2 + p.2).val) :
    ContDiffAt ℝ ∞ (H.point a) p := by
  have h := Moving.input_smooth (K:=fun _ => H) (U:=fun q : Point X => q.1.1)
    (P:=fun q : Point X => q.1.2) (k.regular.moving p)
    contDiffAt_fst.fst contDiffAt_fst.snd
  exact Input.tensor (V:=Prod.snd) a h k.positive_base contDiffAt_snd m

end Sheet

end Ricci5.Pencil
