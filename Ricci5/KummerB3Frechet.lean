import Ricci5.KummerB3Graph

/-! # The Fréchet differential of the graph for arbitrary metric parameters -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}
open Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {G : E → End H} {G' : E →L[ℝ] End H}
  {u : E → Matrix I J ℝ} {A : E → I → H} {B : E → J → H}

def probeAt (v w : H) : End H →L[ℝ] ℝ :=
  (1/2:ℝ) • (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ H v)

theorem probeAt_apply (v w : H) (G : End H) : probeAt v w G = (1/2:ℝ)*⟪G v,w⟫ := by
  simp [probeAt,real_inner_comm w]

variable (fields : ∀ᶠ y in 𝓝 x, Frame P e k (G y) (u y) (A y) (B y))
    (ell : ∀ᶠ y in 𝓝 x, Elliptic (G y)) (d : HasFDerivAt G G' x)

include fields ell d

theorem graph_error (i : I) (j : J) :
    (fun y => u y i j - u x i j - probeAt (A x i) (B x j) (G y - G x))
      =o[𝓝 x] fun y => y-x := by
  obtain ⟨K,k'⟩ := d.isBigO_sub.bound
  have b : Tendsto (fun y => ‖B y j - B x j‖) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (show ∀ᶠ y in 𝓝 x, ‖B y j - B x j‖ ≤ 2*‖G y-G x‖*‖B x j‖ by
        filter_upwards [fields,ell] with y h t
        exact h.minus.lipschitz fields.self_of_nhds.minus t j)
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp d.continuousAt).const_mul 2).mul_const ‖B x j‖
  apply IsLittleO.of_bound
  intro ε he
  have small : ∀ᶠ y in 𝓝 x, (1/2:ℝ)*K*‖A x i‖ * ‖B y j - B x j‖ < ε :=
    (b.const_mul ((1/2:ℝ)*K*‖A x i‖)).eventually (gt_mem_nhds (by simpa))
  filter_upwards [fields,small,k'] with y h t l
  change ‖G y-G x‖ ≤ K*‖y-x‖ at l
  rw [fields.self_of_nhds.polarize h,probeAt_apply,← mul_sub,← inner_sub_right,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _ ≤ 1/2 * ((K*‖y-x‖*‖A x i‖) * ‖B y j - B x j‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((G y-G x).le_of_opNorm_le l _) (norm_nonneg _))
    _ = (1/2*K*‖A x i‖ * ‖B y j - B x j‖) * ‖y-x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right t.le (norm_nonneg _)

theorem graph_fderiv (i : I) (j : J) :
    HasFDerivAt (fun y => u y i j) ((probeAt (A x i) (B x j)).comp G') x := by
  let L := probeAt (A x i) (B x j)
  have a := (L.hasFDerivAt.comp x d)
  apply hasFDerivAt_iff_isLittleO.mpr
  have r := (graph_error fields ell d i j).add (hasFDerivAt_iff_isLittleO.mp a)
  apply r.congr' _ (EventuallyEq.rfl)
  filter_upwards with y
  simp only [Function.comp_apply,map_sub,L]
  ring

end Ricci5.Kummer.Projection.Graph
