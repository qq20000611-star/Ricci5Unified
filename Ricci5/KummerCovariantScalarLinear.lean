import Ricci5.KummerCovariantScalarPeak

/-! # Linearity of the scalar Laplacian and restriction to a linear subspace -/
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

theorem add (a : Frame X ι) (g : X → Form X) (B : X → Sharp X)
    {k : X → ℝ} (h : ContDiff ℝ 2 f) (e : ContDiff ℝ 2 k) (r : ℝ) (x : X) :
    lap a g B (f + r • k) x = lap a g B f x + r * lap a g B k x := by
  have n : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have m : ContDiff ℝ 1 (fderiv ℝ k) := e.fderiv_right (by norm_num)
  have q : fderiv ℝ (f+r • k) = fderiv ℝ f + r • fderiv ℝ k := by
    funext p
    have s := e.differentiable (by norm_num) p
    rw [fderiv_add (h.differentiable (by norm_num) p) (s.const_smul _),
      fderiv_const_smul s]
    rfl
  have s := m.differentiable one_ne_zero x
  simp only [lap,hess0,q,fderiv_add (n.differentiable one_ne_zero x) (s.const_smul r),
    fderiv_const_smul s,Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

omit [FiniteDimensional ℝ X] in
theorem restrict {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {f : Y → ℝ} (n : ContDiff ℝ 2 f) (x y z : X) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) x y z =
      fderiv ℝ (fderiv ℝ f) (L x) (L y) (L z) := by
  have d : ContDiff ℝ 1 (fderiv ℝ f) := n.fderiv_right (by norm_num)
  have a : ContDiffAt ℝ 1 (fderiv ℝ (f ∘ L)) x :=
    (n.comp L.contDiff).contDiffAt.fderiv_right (by norm_num)
  have b := L.hasFDerivAt.comp_hasDerivAt 0 (ray_diff x y)
  have u := evald ((d.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 b) (L z)
  simp only [Function.comp_apply,ray_zero] at u
  apply (evald (line (a.differentiableAt one_ne_zero) y) z).unique
  apply u.congr_of_eventuallyEq
  filter_upwards with t
  rw [fderiv_comp _ (n.differentiable (by norm_num) _) L.differentiableAt,L.fderiv]
  rfl

end Ricci5.CovariantScalar
