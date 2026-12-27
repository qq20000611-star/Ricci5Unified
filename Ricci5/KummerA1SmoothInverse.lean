import Ricci5.KummerA1SpaceTime
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # A smooth inverse on the full open image of the chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def Diffeo (D : Set Y) (φ : Position) : Prop :=
  smoothMap D φ ∧ InjOn (lift φ) D ∧ IsOpen (lift φ '' D) ∧
    ∃ g : Y → Y, LeftInvOn g (lift φ) D ∧ RightInvOn g (lift φ) (lift φ '' D) ∧
      MapsTo g (lift φ '' D) D ∧ ∀ y ∈ lift φ '' D, ContDiffAt ℝ ∞ g y

theorem inverse_branch [OpenD D] {f : Y → Y} (b : InjOn f D)
    (e : z ∈ D) (v : ContDiffAt ℝ ∞ f z) (j : (fderiv ℝ f z).IsInvertible) :
    f '' D ∈ 𝓝 (f z) ∧ ContDiffAt ℝ ∞ (Function.invFunOn f D) (f z) := by
  obtain ⟨L,h⟩ := j
  have d : HasFDerivAt f (L : Y →L[ℝ] Y) z := h.symm ▸ (v.differentiableAt (by simp)).hasFDerivAt
  have c : (∞ : ℕ∞ω) ≠ 0 := by simp
  let W := v.localInverse d c
  have m : ContDiffAt ℝ ∞ W (f z) := v.to_localInverse d c
  have q : W (f z) = z := v.localInverse_apply_image d c
  let u := v.toOpenPartialHomeomorph f d c
  have r : ∀ᶠ y in 𝓝 (f z), f (W y) = y := by
    filter_upwards [u.open_target.mem_nhds (v.image_mem_toOpenPartialHomeomorph_target d c)]
      with y t
    exact u.right_inv t
  have k : ∀ᶠ y in 𝓝 (f z), W y ∈ D := m.continuousAt.eventually
    ((domain_open D).eventually_mem (q.symm ▸ e))
  constructor
  · filter_upwards [k,r] with y h w
    exact ⟨_,h,w⟩
  apply m.congr_of_eventuallyEq
  filter_upwards [k,r] with y t w
  exact (congrArg (Function.invFunOn f D) w.symm).trans (b.leftInvOn_invFunOn t)

theorem RegularChart.diffeo (h : RegularChart S T R L a G Z A φ)
    {C : ℝ} (c : BiLip (cyl S T L) φ C) : Diffeo (cyl S T L) φ := by
  have d := c.injective
  have b := fun {z} (e : z ∈ cyl S T L) =>
    inverse_branch d e (h.jet.map.lift e) (h.invertible e)
  refine ⟨h.jet.map,d,isOpen_iff_mem_nhds.mpr ?_,Function.invFunOn _ _,d.leftInvOn_invFunOn,
    ?_,?_,?_⟩
  · rintro _ ⟨z,e,rfl⟩; exact (b e).1
  · rintro _ ⟨z,e,rfl⟩; rw [d.leftInvOn_invFunOn e]
  · rintro _ ⟨z,e,rfl⟩; rwa [d.leftInvOn_invFunOn e]
  rintro _ ⟨z,e,rfl⟩; exact (b e).2

end Ricci5.Kummer.AxisChart
