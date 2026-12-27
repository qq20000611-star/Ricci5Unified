import Ricci5.KummerMeridianAxialTerm

/-! # Thermal projection of the reference residual for every admissible two-jet -/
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

def physical (a : Frame Space4 ι) (u : Stroke) (x : Space4) : Mat4 :=
  Matrix.of fun i j => (radial.input u x).free a.axial (up (Spatial.unit i)) (up (Spatial.unit j))

theorem physical_eq (a : Frame Space4 ι) (h : Mark.Band u.value) (m : x ∈ chart 0)
    (k : ∀ s, ALE.regular (A s)) (d : ContDiff ℝ 2 A) (e : A =ᶠ[𝓝 0] u.curve) :
    physical a u x = ALE.coreForce A u.clock 0 0 0 x := by
  have b : ALE.area A =ᶠ[𝓝 0] area u := e.mono fun y r => congrArg magnitude r
  have l : ALE.area u.clock 0 = size u := by simp [ALE.area,size]
  rw [ALE.coreForce,ALE.horizontalTerm,zero_smul,sub_zero,axial_germ b (germ k d e),
    ALE.strain_eq (clock_diff h) (by rw [l]; exact h.pos) m,clock_spin h,l]
  funext i j
  exact tangent h m a i j

theorem thermal (a : Frame Space4 ι) (h : Mark.Band u.value) :
    ALE.project u.value (physical a u) = u.speed - u.bend := by
  obtain ⟨A,k,d,e⟩ := extend h
  have g := Foliation.project_congr (v:=u.value) h.1 (P₀:=physical a u)
    (P₁:=ALE.coreForce A u.clock 0 0 0) (fun x m => physical_eq a h m.1 k d e)
  have j : A 0 = u.value := e.self_of_nhds.trans u.at_zero
  have f : deriv A =ᶠ[𝓝 0] u.tangent := e.eventuallyEq_nhds.mono fun y r =>
    r.deriv_eq.trans (u.curve_rate y).deriv
  have q := ALE.thermal k d (u.time_rate 0).differentiableAt (z:=0)
    (u.clock_zero.trans j.symm) 0
  rw [j,(u.time_rate 0).deriv,f.deriv_eq,(u.slope_rate 0).deriv,zero_smul,sub_zero] at q
  exact g.trans q

end Ricci5.Meridian
