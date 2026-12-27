import Ricci5.KummerCoveringChain
import Ricci5.KummerMagnifyInput

/-! # Spatial and temporal scaling of a scalar of length one -/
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

open Magnify (Related)
open Pencil (along ticks first second)

structure Scaled (r : ℝ) (d e : Balance.Data Room ℝ) : Prop where
  time : d.t = r * e.t
  diff : d.d = e.d
  hess : d.dd = r • e.dd

theorem scale_const {f : Room → ℝ} (a : ContDiffAt ℝ 2 f p) (v : ℝ) :
    fderiv ℝ (fderiv ℝ (v • f)) p = v • fderiv ℝ (fderiv ℝ f) p := by
  have j : fderiv ℝ (v • f) =ᶠ[𝓝 p] v • fderiv ℝ f :=
    (a.eventually (by simp)).mono fun _ d =>
      ((d.differentiableAt (by norm_num)).hasFDerivAt.const_smul v).fderiv
  have k : ContDiffAt ℝ 1 (fderiv ℝ f) p := a.fderiv_right (by norm_num)
  exact j.fderiv_eq.trans ((k.differentiableAt one_ne_zero).hasFDerivAt.const_smul v).fderiv

variable (k : Related r s u w)
    (a : ContDiffAt ℝ ∞ F (w.value,x)) (b : ContDiffAt ℝ ∞ P (u.value,r • x))
    (e₀ : ∀ᶠ y in 𝓝 (w.value,x), r * F y = P (s • y.1,r • y.2))
include k a b e₀

theorem scaled (pr : 0 < r) : Scaled r (data F w x) (data P u (r • x)) := by
  have e : r • along F w =ᶠ[𝓝 ((0:ℝ),x)] fun p => along P u (r • p) := by
    filter_upwards [(Mount.approach w x).eventually e₀] with p q
    change r * F (w.curve p.1,p.2) = P (u.curve (r*p.1),r • p.2)
    rw [q,k.path]
  have i : ContDiffAt ℝ 2 (along P u) (r • ((0:ℝ),x)) := by
    rw [Magnify.Matches.orig]
    exact Pencil.smooth (b.of_le (by simp))
  have j : ContDiffAt ℝ 2 (along F w) (0,x) := Pencil.smooth (a.of_le (by simp))
  constructor
  · have l := Pencil.rate (u:=w) (a.differentiableAt (by simp))
    have h := Pencil.rate (u:=u) (b.differentiableAt (by simp))
    have f := h.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul (r^2)) (by simp)
    rw [mul_one] at f
    change ticks F w x = r * ticks P u (r • x)
    apply mul_left_cancel₀ pr.ne'
    rw [←mul_assoc,←sq]
    refine (l.const_mul r).unique (f.congr_of_eventuallyEq ?_)
    filter_upwards [(approach_clock w x).eventually e₀] with t g
    change r * F (w.clock t,x) = P (u.clock (r^2*t),r • x)
    rw [g,k.clock]
  · have h := Magnify.first (i.differentiableAt (by norm_num)) e
    rw [Magnify.Matches.orig,((j.differentiableAt (by norm_num)).hasFDerivAt.const_smul r).fderiv] at h
    exact smul_right_injective _ pr.ne' h
  · have h := Magnify.second i e
    rw [Magnify.Matches.orig,scale_const j,sq,←smul_smul] at h
    exact smul_right_injective _ pr.ne' h

end Ricci5.Covering
