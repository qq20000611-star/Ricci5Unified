import Ricci5.KummerStillEven
import Ricci5.KummerPencilTransport

/-! # First variation of the full baseline at zero axial scale -/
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

def direction (u : Stroke) : Stroke := (0,u.slope,0,0)

theorem variation (u : Stroke) :
    HasDerivAt (fun r => u.dilate r) (direction u) 0 := by
  have q : HasDerivAt (fun r : ℝ => r^2) 0 0 := by
    have l := (hasDerivAt_id' (0:ℝ)).pow 2
    norm_num at l
    exact l
  simpa [Stroke.dilate,direction] using
    (hasDerivAt_const (0:ℝ) u.value).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const u.slope).prodMk
        ((q.smul_const u.bend).prodMk (q.smul_const u.speed)))

theorem smooth_free (m : H.Sound u.value x) (a : Frame (Space X) ι) (y z : Space X) :
    ContDiffAt ℝ ∞ (fun w : Stroke => (H.input w x).free a y z) u := by
  have g := Sheet.Moving.input_smooth (K:=fun _ => H) (U:=id) (P:=fun _ : Stroke => x)
    (m.regular.moving u) contDiffAt_id contDiffAt_const
  exact Input.free_smooth a y z g m.positive_base

theorem variation_zero (m : H.Sound u.value x) (h : Quiet H a u.value x) (y z : Space X) :
    HasDerivAt (fun r => (H.input (u.dilate r) x).free a y z) 0 0 := by
  let F := fun w => (H.input w x).free a y z
  have g : DifferentiableAt ℝ F (stop u.value) :=
    (smooth_free (u:=stop u.value) m a y z).differentiableAt (by simp)
  have k (v : Stroke) (d : v.value = u.value) :
      HasDerivAt (fun r => F (v.dilate r)) (fderiv ℝ F (stop u.value) (direction v)) 0 := by
    have r : v.dilate 0 = stop u.value := by rw [dilate_zero,d]
    have j := g.hasFDerivAt
    rw [←r] at j
    rw [←r]
    exact j.comp_hasDerivAt _ (variation v)
  have l := k (freeze u) rfl
  have j := l
  conv at j => arg 3; rw [←neg_zero (G:=ℝ)]
  have n := j.scomp 0 (show HasDerivAt (fun r : ℝ => -r) (-1) 0 from
    (hasDerivAt_id' (0:ℝ)).neg)
  have t := n.congr_of_eventuallyEq (show (fun r => F ((freeze u).dilate r)) =ᶠ[𝓝 0]
      (fun r => F ((freeze u).dilate (-r))) from Eventually.of_forall fun r => even m h r y z)
  have b := l.unique t
  simp only [smul_eq_mul,neg_one_mul] at b
  convert k u rfl using 1
  change 0 = fderiv ℝ F (stop u.value) (direction (freeze u))
  linarith

end Ricci5.Still
