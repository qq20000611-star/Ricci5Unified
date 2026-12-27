import Ricci5.KummerRoughSystem

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Entrywise first derivatives of the inverse metric and of the
Christoffel symbols. These formulas only need the positive definite
twice differentiable germ already used by the rough system. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {m : MetricField} {x : E}

private theorem inverse_entry_diff (h : RegularAt m x) (i j : I) :
    DifferentiableAt ℝ (fun z => (m z)⁻¹ i j) x :=
  (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' i j).limit_diff

/-- Differentiate the product of the metric with its inverse and solve
for a column of the derivative of the inverse. -/
theorem inverse_entry_deriv (h : RegularAt m x) (i k a : I) :
    D (fun y => (m y)⁻¹ i k) a x =
      - ∑ l, ∑ b, (m x)⁻¹ i l * D (fun z => m z l b) a x * (m x)⁻¹ b k := by
  let v : E := fun b => D (fun z => (m z)⁻¹ b k) a x
  have col (l : I) : (m x *ᵥ v) l =
      - ∑ b, D (fun z => m z l b) a x * (m x)⁻¹ b k := by
    have e : (fun z => ∑ b, m z l b * (m z)⁻¹ b k) =ᶠ[𝓝 x]
        fun _ => (1 : CoordinateMatrix 4) l k := by
      filter_upwards [h.positive] with z hz
      exact congrArg (fun A : CoordinateMatrix 4 => A l k)
        ((m z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hz.det_pos.ne'))
    have d := partial_germ_eq e a
    have dm (b : I) := (h.smooth l b).differentiableAt (by norm_num)
    rw [partial_sum_at (f:=fun b z => m z l b * (m z)⁻¹ b k)
      (fun b => (dm b).mul (inverse_entry_diff h b k)),partialDeriv_const] at d
    simp_rw [partial_mul_at (dm _) (inverse_entry_diff h _ k),Finset.sum_add_distrib] at d
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans d)
  calc
    _ = ((m x)⁻¹ *ᵥ (m x *ᵥ v)) i := by
      rw [Matrix.mulVec_mulVec,(m x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.at_point.det_pos.ne'),
        Matrix.one_mulVec]
    _ = ∑ l, (m x)⁻¹ i l * (m x *ᵥ v) l := rfl
    _ = _ := by simp_rw [col,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,mul_assoc]

/-- Product rule for the Christoffel coefficients with the inverse
metric derivative left explicit. -/
theorem connection_entry_deriv (h : RegularAt m x) (l i k j : I) :
    D (fun z => christoffel m z l i k) j x =
      (1/2 : ℝ) * ∑ a, (D (fun z => (m z)⁻¹ l a) j x *
        (D (fun z => m z k a) i x + D (fun z => m z i a) k x - D (fun z => m z i k) a x) +
        (m x)⁻¹ l a * (D (D (fun z => m z k a) i) j x + D (D (fun z => m z i a) k) j x -
          D (D (fun z => m z i k) a) j x)) := by
  let H (a : I) (y : E) :=
    D (fun z => m z k a) i y + D (fun z => m z i a) k y - D (fun z => m z i k) a y
  have dm (b c d : I) := SpatialJet.partial_differentiable (h.smooth b c) d
  have dh (a : I) : DifferentiableAt ℝ (H a) x :=
    ((dm k a i).add (dm i a k)).sub (dm i k a)
  have ds (a : I) : DifferentiableAt ℝ (fun y => (m y)⁻¹ l a * H a y) x :=
    (inverse_entry_diff h l a).mul (dh a)
  have dt : DifferentiableAt ℝ (fun y => ∑ a, (m y)⁻¹ l a * H a y) x :=
    DifferentiableAt.fun_sum fun a _ => ds a
  change D (fun y => (1/2 : ℝ) * ∑ a, (m y)⁻¹ l a * H a y) j x = _
  rw [partial_mul_at (differentiableAt_const (1/2:ℝ)) dt,
    partialDeriv_const,zero_mul,zero_add,partial_sum_at ds]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [partial_mul_at (inverse_entry_diff h l a) (dh a)]
  unfold H
  rw [sub_d ((dm k a i).fun_add (dm i a k)) (dm i k a),add_d (dm k a i) (dm i a k)]

end Ricci5.Kummer.Schauder.SecondOrder
