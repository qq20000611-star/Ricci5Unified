import Ricci5.KummerCoveringTransport

/-! # Scalar chain rules for transitions -/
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
variable {σ s r t α β : ℝ} {b v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}

open Kummer.Residual (line ray ray_zero ray_tendsto evald change along_comp)
open Pencil (along)
variable {φ : Room → Room} {f g : Room → ℝ}

theorem composed (a : ContDiffAt ℝ 3 φ p) (b : ContDiffAt ℝ 2 g (φ p))
    (e : f =ᶠ[𝓝 p] g ∘ φ) (x : Room) :
    fderiv ℝ f p x = fderiv ℝ g (φ p) (fderiv ℝ φ p x) := by
  rw [e.fderiv_eq,fderiv_comp _ (b.differentiableAt (by norm_num))
    (a.differentiableAt (by norm_num))]
  rfl

theorem twice (a : ContDiffAt ℝ 3 φ p) (b : ContDiffAt ℝ 2 g (φ p)) (d : ContDiffAt ℝ 2 f p)
    (e : f =ᶠ[𝓝 p] g ∘ φ) (x y : Room) :
    fderiv ℝ (fderiv ℝ f) p x y =
      fderiv ℝ (fderiv ℝ g) (φ p) (fderiv ℝ φ p x) (fderiv ℝ φ p y) +
      fderiv ℝ g (φ p) (fderiv ℝ (fderiv ℝ φ) p x y) := by
  have c := a.continuousAt.tendsto
  have h : ∀ᶠ q in 𝓝 p, fderiv ℝ f q y = fderiv ℝ g (φ q) (fderiv ℝ φ q y) := by
    filter_upwards [a.eventually (by simp), c.eventually (b.eventually (by simp)),
      eventually_eventually_nhds.mpr e] with q i j k
    exact composed i j k y
  have da : ContDiffAt ℝ 1 (fderiv ℝ φ) p := a.fderiv_right (by norm_num)
  have db : ContDiffAt ℝ 1 (fderiv ℝ g) (φ p) := b.fderiv_right (by norm_num)
  have dd : ContDiffAt ℝ 1 (fderiv ℝ f) p := d.fderiv_right (by norm_num)
  have m := evald (line (dd.differentiableAt one_ne_zero) x) y
  have n := evald (line (da.differentiableAt one_ne_zero) x) y
  have v := along_comp (a.differentiableAt (by norm_num)) (db.differentiableAt one_ne_zero) x
  have l : (fun t => fderiv ℝ f (ray p x t) y) =ᶠ[𝓝 0]
      fun t => fderiv ℝ g (φ (ray p x t)) (fderiv ℝ φ (ray p x t) y) :=
    (ray_tendsto p x).eventually h
  simpa only [ray_zero] using! (m.congr_of_eventuallyEq l.symm).unique (v.clm_apply n)

theorem approach_clock (u : Stroke) (x : C2) :
    Tendsto (fun t => (u.clock t,x)) (𝓝 0) (𝓝 (u.value,x)) := by
  have c := (u.time_rate 0).continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x:=x))
  simpa using c

variable {ψ : C2 → C2}

theorem follows (a : ContDiffAt ℝ 3 (Mount.map 1 ψ) (0,x)) {J : Room ≃L[ℝ] Room}
    (j : J.toContinuousLinearMap = fderiv ℝ (Mount.map 1 ψ) (0,x))
    (b : ContDiffAt ℝ ∞ F (u.value,x)) (d : ContDiffAt ℝ ∞ P (u.value,ψ x))
    (e : ∀ᶠ y in 𝓝 (u.value,x), F y = P (y.1,ψ y.2)) :
    Follows (data F u x) (data P u (ψ x)) (change a J j) := by
  have f := Pencil.smooth (u:=u) (b.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
  have g := Pencil.smooth (u:=u) (d.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
  have k : along F u =ᶠ[𝓝 (0,x)] along P u ∘ Mount.map 1 ψ := by
    filter_upwards [(Mount.approach u x).eventually e] with p q
    simpa only [Function.comp_apply,along,Mount.map,one_mul] using q
  have m : ContDiffAt ℝ 2 (along P u) (Mount.map 1 ψ (0,x)) := by simpa
  constructor
  · have l : (fun t => F (u.clock t,x)) =ᶠ[𝓝 0] fun t => P (u.clock t,ψ x) :=
      (approach_clock u x).eventually e
    exact ((Pencil.rate (u:=u) (b.differentiableAt (by simp))).congr_of_eventuallyEq
      l.symm).unique
        (Pencil.rate (u:=u) (d.differentiableAt (by simp)))
  · intro p
    have l := composed a m k p
    rw [Mount.map_zero,←j] at l
    exact l
  · intro p q
    have l := twice a m f k p q
    rw [Mount.map_zero,←j] at l
    exact l

end Ricci5.Covering
