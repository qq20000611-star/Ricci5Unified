import Ricci5.KummerMeridianProjection
import Ricci5.KummerEndLocalRegion
import Ricci5.KummerRecenterPhysical

/-! # The localized moment of the radial residual -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem pick (a : Frame Space4 ι) (h : Mark.Band u.value) (s : Recenter.Small u.value) :
    Recenter.pick u.value (physical a u) = u.speed - u.bend := by
  obtain ⟨A,k,d,e⟩ := extend h
  have j : A 0 = u.value := e.self_of_nhds.trans u.at_zero
  have q := Recenter.preserved k d (u.time_rate 0).differentiableAt (z:=0)
    (u.clock_zero.trans j.symm) (j.symm ▸ s) 0
  rw [j] at q
  rw [←thermal a h,TestZone.pick_eq (v:=u.value) h.pos
    (H:=ALE.coreForce A u.clock 0 0 0) (fun x m => physical_eq a h m.1 k d e),q]
  exact Foliation.project_congr h.1 (fun x m => (physical_eq a h m.1 k d e).symm)

theorem angle [FlatShape] (m : x ∈ chart 0) (b : ℝ) (v : Spin) :
    fderiv ℝ (BoltFrame.point false) x (ALE.beta b v x) =
      ALE.affineField false b v (BoltFrame.point false x) := by
  have l := ALE.to_mem (a:=1) (by norm_num) m
  let y := ALE.toEuler (1^2) x
  have e : ALE.fromEuler 1 y = x := ALE.from_to 1 m
  have r : fderiv ℝ (ALE.fromEuler 1) y (ALE.beta b v (ALE.fromEuler 1 y)) =
      ALE.beta b v (ALE.fromEuler 1 y) := by
    rw [Spatial.jac_eq (by norm_num) l,Spatial.multiply_apply,ALE.eulerJac]
    funext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [ALE.beta_zero]
  rw [←e,←r,BoltFrame.compose (by norm_num) l,BoltFrame.tangent (by norm_num) l,
    ALE.tangent_field (by norm_num) l,BoltFrame.point_north]

end Ricci5.Meridian
