import Mathlib.Analysis.Calculus.Deriv.Prod
import Ricci5.KummerB4Classical
import Ricci5.KummerB4Pullback

/-! # Time-dependent pullback and the material velocity in regular coordinates -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {t : ℝ} {q : V} {g : ℝ → V → Form V} {H : Lin (ℝ × V) (Form V)}

omit [FiniteDimensional ℝ V] in
theorem moving_value (e : HasFDerivAt (Function.uncurry g) H (t,q))
    (a : DifferentiableAt ℝ (g t) q) {u : ℝ → V} {v : V}
    (d : HasDerivAt u v t) (e₀ : u t = q) :
    HasDerivAt (fun r => g r (u r)) (H (1,0) + fderiv ℝ (g t) q v) t := by
  subst q
  have dc := (hasDerivAt_id' t).prodMk d
  have dv := (hasDerivAt_const (0:ℝ) t).prodMk (ray_diff (u t) v)
  have dh := e
  conv at dh => arg 3; rw [←ray_zero (u t) v]
  have eq : H (0,v) = fderiv ℝ (g t) (u t) v :=
    (dh.comp_hasDerivAt (l:=Function.uncurry g) (f:=fun x => (t,ray (u t) v x)) 0 dv).unique (line a v)
  have h := e.comp_hasDerivAt (l:=Function.uncurry g) (f:=fun r => (r,u r)) t dc
  rw [show ((1:ℝ),v) = ((1:ℝ),(0:V))+(0,v) by simp,map_add,eq] at h
  exact h

def motion {c : Change V} {p : V} {φ : ℝ → V → V} {h : ℝ → V → Form V}
    {vel w : V} {dw : V → V} {L U : Form V} {A : Lin V V}
    (pull : ∀ᶠ r in 𝓝 t, Pullback (φ r) (g r) (h r) p)
    (hj : c.J.toContinuousLinearMap = fderiv ℝ (φ t) p)
    (jac : HasDerivAt (fun r => fderiv ℝ (φ r) p) A t)
    (j : c.J w = vel) (dj : ∀ x, c.J (dw x) + c.K x w = A x)
    (ht : HasDerivAt (fun r => g r (φ r p))
      (L + fderiv ℝ (g t) (φ t p) vel) t)
    (target : HasDerivAt (fun r => h r p) U t) :
    Motion c (spatial (g t) (φ t p)) L U w dw where
  velocity := vel
  space := A
  transport := j
  mixed := dj
  time x y := by
    have eq : (fun r => h r p x y) =ᶠ[𝓝 t] fun r =>
        g r (φ r p) (fderiv ℝ (φ r) p x) (fderiv ℝ (φ r) p y) :=
      pull.mono fun _ hr => hr.self_of_nhds x y
    have s := ((evald (evald target x) y).congr_of_eventuallyEq eq.symm).unique
      ((ht.clm_apply (evald jac x)).clm_apply (evald jac y))
    simpa only [←hj,add_apply] using! s

end Ricci5.Kummer.Residual
