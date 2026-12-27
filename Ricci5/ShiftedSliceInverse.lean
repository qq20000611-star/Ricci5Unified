import Ricci5.ShiftedSliceContraction

/-! Inverse metric in the non-coordinate splitting, differentiability
of the tangential inverse in every ambient coordinate, and the trace. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

variable {G : CoordinateMatrix (d+1)}

theorem inverse_column (h : G.PosDef) (u : Fin (d+1)) :
    G *ᵥ (fun i => G⁻¹ i u)=Pi.single u 1 := by
  funext i
  change (G * G⁻¹) i u=_
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')]
  simp [Matrix.one_apply,Pi.single_apply]

theorem inverse_horizontal (h : G.PosDef) (i j : Fin d) :
    horizontal G (fun a => G⁻¹ a j.succ) i = (tangents G)⁻¹ i j := by
  have t : tailCov (Pi.single j.succ (1:ℝ))=Pi.single j 1 := by
    funext k
    simp [tailCov,Pi.single_apply]
  rw [horizontal_inverse h,inverse_column h,t]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]

theorem inverse_horizontal_zero (h : G.PosDef) :
    horizontal G (fun a => G⁻¹ a 0) = 0 := by
  have t : tailCov (Pi.single (0 : Fin (d+1)) (1:ℝ))=0 := by
    funext k
    simp [tailCov,Pi.single_apply]
  rw [horizontal_inverse h,inverse_column h,t,mulVec_zero]

theorem tangent_inverse_diff (h : RegularAt g x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => (tangents (g y))⁻¹ i j) x := by
  have a (u v) := (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' u v).limit_diff
  apply ((a i.succ j.succ).sub ((normal_diff h i.succ).mul (a 0 j.succ))).congr_of_eventuallyEq
  filter_upwards [h.positive] with y hy
  rw [← inverse_horizontal hy,horizontal,Pi.sub_apply,Pi.mul_apply,normal_succ,neg_mul,sub_neg_eq_add]

theorem raised_diff (h : RegularAt g x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => raised g y i j) x := by
  simp only [raised,Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (tangent_inverse_diff h i k).mul (strain_diff h k j)

theorem normal_trace_column (h : RegularAt g x) (j : Fin (d+1)) :
    ∑ i, (g x)⁻¹ i j * OrthogonalSlice.fibreRicci g x i j =
      normalRow g x j * normal (g x) j / depth g x ^ 2 +
      (fun k => OrthogonalSlice.fibreRicci g x k.succ j) ⬝ᵥ
        horizontal (g x) (fun a => (g x)⁻¹ a j) := by
  have n : 0<depth g x := lapse_pos h.at_point
  have e := resolve (g x) (fun a => OrthogonalSlice.fibreRicci g x a j)
    (fun a => (g x)⁻¹ a j)
  rw [dotProduct_comm] at e
  refine e.trans ?_
  congr 1
  change normalRow g x j * (g x)⁻¹ 0 j=_
  rw [real_metric_symm h.at_point.inv 0 j,normal_inverse h.at_point j,depth]
  have b : 0 < lapse (g x) := n
  field_simp

theorem split_scalar {g : Space5 → MetricMatrix} {x : Space5} (h : RegularAt g x) :
    scalar g x=normalNormal g x/depth g x^2 +
      ∑ j : Fin 4, ∑ i : Fin 4, (tangents (g x))⁻¹ i j*ricci g x i.succ j.succ := by
  change ∑ i, ∑ j, (g x)⁻¹ i j*OrthogonalSlice.fibreRicci g x i j=_
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j _ => normal_trace_column h j),Finset.sum_add_distrib,← Finset.sum_div]
  refine congrArg (fun u => normalNormal g x / depth g x ^ 2 + u) ?_
  rw [Fin.sum_univ_succ,inverse_horizontal_zero h.at_point,dotProduct_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [inverse_horizontal h.at_point,mul_comm]
  rfl

end Ricci5.LocalMetric.ShiftedSlice
