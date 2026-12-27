import Ricci5.KummerCovariantScalarBochner

/-! # Coordinate invariance of the scalar connection Laplacian -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

variable {φ : X → X} {c : Change X} {rB : X → Sharp X}

omit [FiniteDimensional ℝ X] in
theorem chain (p : ContDiffAt ℝ 2 φ x) (l : ContDiffAt ℝ 2 f (φ x)) (y z : X) :
    fderiv ℝ (fderiv ℝ (f ∘ φ)) x y z =
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x y) (fderiv ℝ φ x z) +
        fderiv ℝ f (φ x) (fderiv ℝ (fderiv ℝ φ) x y z) := by
  have j : ContDiffAt ℝ 1 (fderiv ℝ (f ∘ φ)) x :=
    (l.comp _ p).fderiv_right (by norm_num)
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) (φ x) := l.fderiv_right (by norm_num)
  have g : ContDiffAt ℝ 1 (fderiv ℝ φ) x := p.fderiv_right (by norm_num)
  have u := (along_comp (p.differentiableAt (by norm_num))
    (h.differentiableAt one_ne_zero) y).clm_apply (evald (line (g.differentiableAt one_ne_zero) y) z)
  simp only [ray_zero] at u
  apply (evald (line (j.differentiableAt one_ne_zero) y) z).unique
  refine u.congr_of_eventuallyEq ?_
  filter_upwards [(ray_tendsto x y).eventually (p.eventually (by simp)),
    (ray_tendsto x y).eventually (p.continuousAt.eventually (l.eventually (by simp)))]
    with t u v
  rw [fderiv_comp _ (v.differentiableAt (by norm_num)) (u.differentiableAt (by norm_num))]
  rfl

theorem pull (p : ContDiffAt ℝ 2 φ x) (l : ContDiffAt ℝ 2 f (φ x))
    (u : Regular g B (φ x)) (v : Regular H rB x)
    (e : c.Pulls (spatial g (φ x)) (spatial H x))
    (j : c.J.toContinuousLinearMap = fderiv ℝ φ x) (k : c.K = second φ x) (y z : X) :
    hess0 H rB (f ∘ φ) x y z = hess0 g B f (φ x) (c.J y) (c.J z) := by
  rw [hess0,chain p l,fderiv_comp _ (l.differentiableAt (by norm_num))
      (p.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply,←j]
  have a : c.J (lc H rB x y z) = lc g B (φ x) (c.J y) (c.J z) +
    fderiv ℝ (fderiv ℝ φ) x y z := by
    have s := e.christoffel u.metric v.metric y z
    rw [k] at s
    exact s
  rw [ContinuousLinearEquiv.coe_coe,a,map_add,hess0]
  ring

end Ricci5.CovariantScalar
