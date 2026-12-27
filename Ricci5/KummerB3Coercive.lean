import Ricci5.KummerB3Graph
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Solving for a signed graph over the exact forms

We vary the covector Y = G A on the orthogonal complement of the
exact forms. The unknown graph coefficients occur as positive squares
in the coercive bilinear form, even for an oblique reference plane.
-/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}
  {L G : End H} {u : Matrix I J ℝ} {A : I → H} {B : J → H}


section
variable [CompleteSpace H] [P.HasOrthogonalProjection]

/-- Solve L y ≡ x modulo P with y in the perpendicular of P. -/
theorem modulo (P : Submodule ℝ H) [P.HasOrthogonalProjection] (h : Elliptic L) (x : H) :
    ∃ y ∈ Pᗮ, L y - x ∈ P := by
  let W := Pᗮ
  let T : End W := W.orthogonalProjectionOnto.comp (L.comp W.subtypeL)
  let b : W →L[ℝ] W →L[ℝ] ℝ := (innerSL ℝ).comp T
  have eval (v w : W) : b v w = ⟪L v,(w:H)⟫ :=
    W.inner_orthogonalProjectionOnto_eq_of_mem_right w (L v)
  have coe : IsCoercive b := by
    refine ⟨1/2,by norm_num,fun v => ?_⟩
    rw [eval]
    change 1/2 * ‖(v:H)‖ * ‖(v:H)‖ ≤ _
    linarith [h v]
  obtain ⟨v,hv⟩ := coe.continuousLinearEquivOfBilin.surjective (W.orthogonalProjectionOnto x)
  refine ⟨v,v.property,?_⟩
  rw [← P.orthogonal_orthogonal]
  apply (W.mem_orthogonal' _).mpr
  intro w hw
  let a : W := ⟨w,hw⟩
  have r := coe.continuousLinearEquivOfBilin_apply v a
  rw [hv,W.inner_orthogonalProjectionOnto_eq_of_mem_right,eval] at r
  exact (inner_sub_left _ _ _).trans (sub_eq_zero.mpr r.symm)

end

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
def penalized (L : End H) (k : J → H) : End H :=
  L + ∑ j, (innerSL ℝ (k j)).smulRight (k j)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem penalty (L : End H) (k : J → H) (y : H) :
    penalized L k y = L y + ∑ j, ⟪y,k j⟫ • k j := by
  simp only [penalized,_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  simp_rw [real_inner_comm y]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Elliptic.penalized (h : Elliptic L) (k : J → H) : Elliptic (penalized L k) := by
  intro y
  rw [penalty,inner_add_left,sum_inner]
  refine (h y).trans (le_add_of_nonneg_right (Finset.sum_nonneg ?_))
  intro j _
  rw [real_inner_smul_left,real_inner_comm (k j)]
  exact mul_self_nonneg _

end Ricci5.Kummer.Projection.Graph

