import Ricci5.KummerStillQuiet
import Ricci5.KummerPencilTransport

/-! # Closedness of the transverse cancellation conditions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : Sheet W} {κ : Type*} [Fintype κ] {d : Frame (Space W) κ} {ψ : Spin × X → W}

theorem continuous_free (H : Sheet X) (u : Stroke) (a : Frame (Space X) ι)
    (y z : Space X) (k : ∀ x, H.Sound u.value x) :
    Continuous (fun x => (H.input u x).free a y z) := by
  rw [continuous_iff_continuousAt]
  intro p
  have m := Sheet.Moving.input_smooth (K:=fun _ => H) (U:=fun _ : X => u)
    (P:=id) ((k p).regular.moving p) contDiffAt_const contDiffAt_id
  exact (Input.free_smooth a y z m (k p).positive_base).continuousAt

theorem quiet_closed (H : Sheet X) (a : Frame (Space X) ι) (b : Spin)
    (h : ∀ x, H.Sound b x) : IsClosed {x | Quiet H a b x} := by
  have e : {x | Quiet H a b x} =
      {x | ∀ y z, (H.input (stop b) x).free a y z = 0} ∩
      {x | ∀ u : Stroke, u.value = b → u.speed = 0 →
        ∀ y, (H.input u x).free a axis (up y) = 0} := by
    ext x
    exact ⟨fun k => ⟨k.static,k.mixed⟩,fun k => ⟨k.1,k.2⟩⟩
  rw [e]
  refine IsClosed.inter ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_eq (continuous_free H _ a y z h) continuous_const
  simp only [ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_eq (continuous_free H u a axis (up y) ?_) continuous_const
  rwa [j]

end Ricci5.Still
