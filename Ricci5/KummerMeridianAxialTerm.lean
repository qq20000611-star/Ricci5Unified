import Ricci5.KummerMeridianPaths

/-! # Locality of the second material variation -/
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

theorem axial_germ {f g : ℝ → ℝ} {v w : ℝ → Spin}
    (a : f =ᶠ[𝓝 t] g) (b : v =ᶠ[𝓝 t] w) (x : Space4) :
    ALE.axial f v t x = ALE.axial g w t x := by
  have j : ALE.strain f v =ᶠ[𝓝 t] ALE.strain g w := by
    filter_upwards [a,b,a.eventuallyEq_nhds] with r h k l
    funext y
    rw [ALE.strain,ALE.strain,h,k]
    exact ALE.change_congr (l.mono fun _ j => by rw [j]) (by simp only [h]; exact .refl _ _)
  rw [ALE.axial,ALE.axial,a.self_of_nhds,b.self_of_nhds,j.self_of_nhds,
    ALE.change_congr (j.mono fun _ r => congrFun r x) (by rw [j.self_of_nhds])]

theorem clock_diff (h : Mark.Band u.value) :
    HasDerivAt (ALE.area u.clock) (change u) 0 := by
  have d := (ALE.regular.area (v:=u.value) h.1).differentiableAt (by simp)
  have k := d.hasFDerivAt
  conv at k => arg 3; rw [←u.clock_zero]
  exact k.comp_hasDerivAt 0 (u.time_rate 0)

theorem clock_spin (h : Mark.Band u.value) :
    ALE.spin u.clock 0 = yaw u := by
  have k : ALE.regular (u.clock 0) := by rw [u.clock_zero]; exact h.1
  rw [spin_rate k (u.time_rate 0).differentiableAt,u.clock_zero,(u.time_rate 0).deriv]
  rfl

end Ricci5.Meridian
