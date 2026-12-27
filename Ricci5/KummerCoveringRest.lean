import Ricci5.KummerCoveringWalk

/-! # The scalar price on a stationary transverse covering -/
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

theorem weave (r : Covers H K ψ (u.value,x))
    {J : Room ≃L[ℝ] Room} (j : J.toContinuousLinearMap = fderiv ℝ (walk ψ u) (0,x))
    (a : ContDiffAt ℝ ∞ F (u.value,x)) (b : ContDiffAt ℝ ∞ P (u.value,ψ (u.value,x)))
    (e₀ : ∀ᶠ z in 𝓝 (u.value,x), F z = P (z.1,ψ z)) (s : u.speed = 0) :
    Follows (data F u x) (data P u (ψ (u.value,x))) (change r.walk_smooth J j) := by
  have f := Pencil.smooth (u:=u) (a.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
  have g := Pencil.smooth (u:=u) (b.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
  have k : along F u =ᶠ[𝓝 (0,x)] along P u ∘ walk ψ u := by
    filter_upwards [(Mount.approach u x).eventually e₀] with p q
    exact q
  have m : ContDiffAt ℝ 2 (along P u) (walk ψ u (0,x)) := by
    rw [Ribbon.walk_centre]; exact g
  constructor
  · simp [data,Pencil.ticks,s,Prod.mk_zero_zero]
  · intro p
    have l := composed r.walk_smooth m k p
    rw [Ribbon.walk_centre,←j] at l
    exact l
  · intro p q
    have l := twice r.walk_smooth m f k p q
    rw [Ribbon.walk_centre,←j] at l
    exact l

theorem cover_price (r : Covers H K ψ (v,x)) (m : H.Sound v x)
    (n : K.Sound v (ψ (v,x)))
    (a : ContDiffAt ℝ ∞ F (v,x)) (b : ContDiffAt ℝ ∞ P (v,ψ (v,x)))
    (e₀ : ∀ᶠ z in 𝓝 (v,x), F z = P (z.1,ψ z)) :
    price H F (stop v) x 0 = price K P (stop v) (ψ (v,x)) 0 := by
  obtain ⟨J,j,d⟩ := carries (u:=stop v) r m n rfl
  have e := weave (F:=F) (P:=P) (u:=stop v) r j a b e₀ rfl
  have s := transport d (healthy (Ribbon.good m)) (healthy (Ribbon.good n)) e
  exact (price_jet H F (stop v) x 0).trans
    (s.trans (price_jet K P (stop v) (ψ (v,x)) 0).symm)

end Ricci5.Covering
