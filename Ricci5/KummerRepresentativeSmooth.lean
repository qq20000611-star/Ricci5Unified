import Ricci5.KummerOrthogonalRepresentative

/-! Multi-parameter smooth dependence in the Hilbert norm,
using a single inverse on the fixed ambient Hilbert space. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : Submodule ℝ H) [P.HasOrthogonalProjection]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {x : X} {G : X → End H} {u w : X → H}

theorem local_representative (g : G x=1) (d : ContinuousAt G x) :
    ∀ᶠ s in 𝓝 x, ∀ y : H, represents P (G s) y (representative P (G s) y) ∧
      ∀ z, represents P (G s) y z → z=representative P (G s) y := by
  have c : ContinuousAt (fun s => adjusted P (G s)) x :=
    continuousAt_const.add (continuousAt_const.mul (d.sub continuousAt_const))
  have v : ∀ᶠ s in 𝓝 x, IsUnit (adjusted P (G s)) :=
    c (Units.isOpen.mem_nhds (show IsUnit (adjusted P (G x)) by
      rw [g,adjusted_one]; exact isUnit_one))
  filter_upwards [v] with s h
  exact fun y => ⟨solved P h y, fun _ r => unique P h r⟩

theorem smooth_at (g : G x=1) (d : ContDiffAt ℝ n G x) (a : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun s => representative P (G s) (u s)) x := by
  have c : ContDiffAt ℝ n (fun s => adjusted P (G s)) x :=
    contDiffAt_const.add (contDiffAt_const.mul (d.sub contDiffAt_const))
  have i : ContDiffAt ℝ n Ring.inverse (adjusted P (G x)) := by
    rw [g,adjusted_one]
    exact contDiffAt_ringInverse ℝ (1 : (End H)ˣ)
  have j : ContDiffAt ℝ n (fun s => standard P (u s)) x :=
    a.sub (P.starProjection.contDiff.contDiffAt.comp x a)
  exact (i.comp x c).clm_apply j

theorem smooth_of_represents (g : G x=1) (d : ContDiffAt ℝ n G x) (a : ContDiffAt ℝ n u x)
    (r : ∀ᶠ s in 𝓝 x, represents P (G s) (u s) (w s)) : ContDiffAt ℝ n w x := by
  apply (smooth_at P g d a).congr_of_eventuallyEq
  filter_upwards [r,local_representative P g d.continuousAt] with s e l
  exact (l _).2 _ e

end Ricci5.PeriodMoments.Harmonic
