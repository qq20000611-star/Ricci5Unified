import Ricci5.KummerCoveringPrice
import Ricci5.KummerRibbonFree
import Ricci5.KummerStillStop

/-! # Transport under transverse isometries depending on the phase -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}
open Ribbon (raw walk raw_metric raw_smooth raw_jet Covers)
open Pencil (along)
open Kummer.Residual (change)
open Still (stop)
variable {ψ : Spin × C2 → C2}

theorem pull_equiv {A B : Room → Form Room} {φ : Room → Room} {D : Sharp Room}
    (e : B =ᶠ[𝓝 p] Relabel.read φ A)
    (q : (spatial B p).Metric D) :
    ∃ J : Room ≃L[ℝ] Room, J.toContinuousLinearMap = fderiv ℝ φ p := by
  have j : Function.Injective (fderiv ℝ φ p) := by
    apply (injective_iff_map_eq_zero _).2
    intro w l
    by_contra r
    have z := q.positive w r
    change 0 < B p w w at z
    rw [e.self_of_nhds] at z
    change 0 < A (φ p) (fderiv ℝ φ p w) (fderiv ℝ φ p w) at z
    simp [l] at z
  exact ⟨Spatial.equiv _ j,rfl⟩

def bare (H : Sheet C2) (u : Stroke) (x : C2) := Weld.realize (H.input u x) 0

theorem carries (r : Covers H K ψ (u.value,x)) (m : H.Sound u.value x)
    (n : K.Sound u.value (ψ (u.value,x))) (s : u.speed = 0) :
    ∃ (J : Room ≃L[ℝ] Room) (j : J.toContinuousLinearMap = fderiv ℝ (walk ψ u) (0,x)),
      (bare H u x).Carries (bare K u (ψ (u.value,x))) (change r.walk_smooth J j) := by
  have v : Pullback (walk ψ u) (raw K u) (raw H u) (0,x) := by
    filter_upwards [r.raw_pull] with z d y w
    rw [d]
    rfl
  have a : ContDiffAt ℝ 2 (raw K u) (walk ψ u (0,x)) := by
    rw [Ribbon.walk_centre]; exact raw_smooth n.regular
  obtain ⟨J,j⟩ := pull_equiv r.raw_pull (raw_metric m)
  have b := v.spatial r.walk_smooth a (raw_smooth m.regular) J j
  rw [Ribbon.walk_centre,raw_jet m.regular,raw_jet n.regular] at b
  refine ⟨J,j,?_,b,?_⟩
  · simp only [bare,Weld.realize,add_zero]
    exact b
  · change J (up (H.advect u x)) = up (K.advect u (ψ (u.value,x)))
    rw [(Still.silent H x s).1,(Still.silent K _ s).1,map_zero,map_zero]

end Ricci5.Covering
