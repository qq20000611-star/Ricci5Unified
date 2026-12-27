import Ricci5.KummerCovariantScalarLap

/-! # The scalar connection Laplacian at an interior maximum -/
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

omit [FiniteDimensional ℝ X] in
theorem second_ray (d : ContDiffAt ℝ 2 f x) (y : X) :
    deriv (deriv (f ∘ ray x y)) 0 = fderiv ℝ (fderiv ℝ f) x y y := by
  have l : ContDiffAt ℝ 1 (fderiv ℝ f) x := d.fderiv_right (by norm_num)
  have e : deriv (f ∘ ray x y) =ᶠ[𝓝 0] fun t => fderiv ℝ f (ray x y t) y := by
    filter_upwards [(ray_tendsto x y).eventually (d.eventually (by simp))] with t u
    have a : HasDerivAt (ray x y) y t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const y).const_add x
    exact ((u.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t a).deriv
  exact e.deriv_eq.trans (evald (line (l.differentiableAt one_ne_zero) y) y).deriv

theorem at_peak (a : Frame X ι) (m : Regular g B x) (d : ContDiffAt ℝ 2 f x)
    (p : IsLocalMax f x) : lap a g B f x ≤ 0 := by
  obtain ⟨b,r⟩ := ortho m.metric
  rw [independent a b]
  apply Finset.sum_nonpos; intro i _
  let y := b.e i
  have c := (ray_diff x y).continuousAt
  have l : IsLocalMax f (ray x y 0) := by rwa [ray_zero]
  have n : ContinuousAt f (ray x y 0) := by rw [ray_zero]; exact d.continuousAt
  have u := Kummer.FlatCone.line_second_nonpos (l.comp_continuous c) (n.comp c)
  rw [second_ray d y] at u
  rw [hess0,r i,p.fderiv_eq_zero]
  exact (sub_zero _).le.trans u

end Ricci5.CovariantScalar
