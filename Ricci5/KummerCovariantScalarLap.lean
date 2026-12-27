import Ricci5.KummerCovariantScalarChange

/-! # Frame independence, continuity and the pullback law for the scalar Laplacian -/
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

variable {φ : X → X} {c : Change X} {rB : X → Sharp X} {κ : Type*} [Fintype κ]

theorem independent (a : Frame X ι) (b : Frame X κ) (g : X → Form X) (B : X → Sharp X)
    (f : X → ℝ) (x : X) : lap a g B f x = lap b g B f x :=
  a.independent b (B x) (show Form X from slot2 p q =>
    fderiv ℝ (fderiv ℝ f) x p q - fderiv ℝ f x (lc g B x p q))

theorem continuous (a : Frame X ι) (m : ∀ p, Regular g B p) (l : ContDiff ℝ 2 f) :
    Continuous (lap a g B f) := by
  have s := (show ContDiff ℝ 1 (lc g B) from contDiff_iff_contDiffAt.mpr
    fun p => Spatial.reg_lc (m p)).continuous
  have b := (show ContDiff ℝ 2 B from contDiff_iff_contDiffAt.mpr
    fun p => Spatial.reg_sharp (m p)).continuous
  have n : ContDiff ℝ 1 (fderiv ℝ f) := l.fderiv_right (by norm_num)
  have e := n.continuous_fderiv one_ne_zero
  have d := n.continuous
  unfold lap hess0
  fun_prop

theorem transport (a : Frame X ι) (p : ContDiffAt ℝ 2 φ x) (l : ContDiffAt ℝ 2 f (φ x))
    (u : Regular g B (φ x)) (v : Regular H rB x)
    (e : c.Pulls (spatial g (φ x)) (spatial H x))
    (j : c.J.toContinuousLinearMap = fderiv ℝ φ x) (k : c.K = second φ x) :
    lap a H rB (f ∘ φ) x = lap a g B f (φ x) := by
  rw [independent a (c.moved a) g B]
  simp only [lap,pull p l u v e j k,e.inverse u.metric v.metric]
  rfl

theorem congr (a : Frame X ι) (g : X → Form X) (B : X → Sharp X)
    {f k : X → ℝ} (w : f =ᶠ[𝓝 x] k) : lap a g B f x = lap a g B k x := by
  simp only [lap,hess0,(w.fderiv (𝕜:=ℝ)).fderiv_eq,w.fderiv_eq]

end Ricci5.CovariantScalar
