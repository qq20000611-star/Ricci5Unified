import Ricci5.KummerA1Axis
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # A scalar implicit branch determined by uniqueness -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem real_isInvertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have u : ∀ r : ℝ, L r = r * L 1 := fun r => by
    have v := L.map_smul r (1:ℝ)
    simpa using v
  let M := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=M)
  · apply ContinuousLinearMap.ext; intro x; simp [M,u x]; field_simp
  · apply ContinuousLinearMap.ext; intro x; simp [M,u x]; field_simp

theorem scalar_branch {D : Set Y} [OpenD D] {g : Y × ℝ → ℝ} {V : Set ℝ}
    (e : z ∈ D) (o : IsOpen V) (v : Z z ∈ V)
    (b : g (z,Z z) = 0)
    (h : ContDiffAt ℝ ∞ g (z,Z z))
    (d : HasDerivAt (fun r => g (z,r)) c (Z z)) (u : c ≠ 0)
    (j : ∀ y ∈ D, ∀ r ∈ V, g (y,r) = 0 → Z y = r) :
    ContDiffAt ℝ ∞ Z z := by
  let P := ContinuousLinearMap.inr ℝ Y ℝ
  have m : HasDerivAt (fun r => (z,r)) (P 1) (Z z) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have l : ((fderiv ℝ g (z,Z z)).comp P).IsInvertible := by
    apply real_isInvertible
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ m).unique d ▸ u
  have a : (∞ : ℕ∞ω) ≠ 0 := by simp
  let W := h.implicitFunction a l
  have w : W z = Z z := h.implicitFunction_apply_self a l
  have r : ContDiffAt ℝ ∞ W z := h.contDiffAt_implicitFunction a l
  apply r.congr_of_eventuallyEq
  have y₀ := r.continuousAt.eventually (o.eventually_mem (w.symm ▸ v))
  filter_upwards [(domain_open _).mem_nhds e,y₀,h.eventually_apply_implicitFunction a l]
    with y q m n
  exact j y q _ m (n.trans b)

end Ricci5.Kummer.AxisChart
