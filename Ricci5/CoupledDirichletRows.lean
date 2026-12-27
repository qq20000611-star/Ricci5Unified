import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! A quantitative finite-system estimate for componentwise Dirichlet
solution maps with coupling between distinct tensor components. -/
noncomputable section
open Function Finset
open scoped NNReal BigOperators
namespace Ricci5.Parabolic

theorem coupled_forcing_unique {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [CompleteSpace E]
    (B : ι → ι → E → E) (c : ι → ι → ℝ≥0) (K : ℝ≥0) (hK : K<1)
    (rows : ∀ i, ∑ j, (c i j:ℝ)≤K)
    (lip : ∀ i j x y, dist (B i j x) (B i j y)≤(c i j:ℝ)*dist x y) (f : ι → E) :
    ∃! u : ι → E, ∀ i, u i=(∑ j, B i j (u j))+f i := by
  let G (u : ι → E) (i : ι) := (∑ j, B i j (u j))+f i
  have hG : ContractingWith K G := by
    refine ⟨hK,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    apply (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).mpr
    intro i
    change dist ((∑ j, B i j (u j))+f i) ((∑ j, B i j (v j))+f i)≤_
    rw [dist_add_right,dist_eq_norm,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖B i j (u j)-B i j (v j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (c i j:ℝ)*dist u v := Finset.sum_le_sum (fun j _ => by
        rw [←dist_eq_norm]
        exact (lip i j (u j) (v j)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v j) (c i j).2))
      _ = (∑ j, (c i j:ℝ))*dist u v := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (rows i) dist_nonneg
  refine ⟨ContractingWith.fixedPoint G hG,fun i => congrFun hG.fixedPoint_isFixedPt.symm i,?_⟩
  intro u hu
  exact hG.fixedPoint_unique (funext (fun i => (hu i).symm))

end Ricci5.Parabolic
