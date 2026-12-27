import Ricci5.FibreCovector

/-! Trace differentiation and linearity of the Bianchi operator,
without treating the inverse metric as constant. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

theorem trace_diff (h : RegularAt g q)
    (a : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) q) :
    DifferentiableAt ℝ (fibreTrace g T) q := by
  unfold fibreTrace
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' i j).limit_diff.mul
      (a j i)

theorem trace_d (h : RegularAt g q)
    (a : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) q) (j : Fin d) :
    D (fibreTrace g T) j q =
      ∑ i, ∑ k, (g q)⁻¹ i k * nablaTensor g T q j i k := by
  change D (fun y => Matrix.trace ((g y)⁻¹*T y)) j q=_
  rw [← trace_covariant h a,trace,Finset.sum_comm]
  simp only [diag_apply,Matrix.mul_apply,Matrix.sub_apply,gradM,C,Matrix.transpose_apply,
    nablaTensor]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [real_metric_symm h.at_point.inv k i]
    simp only [mul_comm]

theorem nabla_sub (a : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) q)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => U y i j) q) (i j k : Fin d) :
    nablaTensor g (T-U) q i j k=nablaTensor g T q i j k-nablaTensor g U q i j k := by
  simp only [nablaTensor,Pi.sub_apply,Matrix.sub_apply,sub_d (a _ _) (b _ _),
    mul_sub,Finset.sum_sub_distrib]
  ring

theorem trace_sub_tensor (g T U : CoordinateSpace d → CoordinateMatrix d) :
    fibreTrace g (T-U) = fun y => fibreTrace g T y - fibreTrace g U y := by
  funext y
  rw [fibreTrace,Pi.sub_apply,mul_sub,trace_sub]
  rfl

theorem bianchi_sub (h : RegularAt g q)
    (a : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) q)
    (b : ∀ i j, DifferentiableAt ℝ (fun y => U y i j) q) (j : Fin d) :
    bianchi g (T-U) q j=bianchi g T q j-bianchi g U q j := by
  rw [bianchi,bianchi,bianchi,trace_sub_tensor,sub_d (trace_diff h a) (trace_diff h b)]
  simp only [fibreDiv,nabla_sub a b,mul_sub,Finset.sum_sub_distrib]
  ring

theorem bianchi_germ (g : CoordinateSpace d → CoordinateMatrix d)
    (a : T =ᶠ[𝓝 q] U) (j : Fin d) : bianchi g T q j = bianchi g U q j := by
  have v : fibreTrace g T =ᶠ[𝓝 q] fibreTrace g U := by
    filter_upwards [a] with y w
    rw [fibreTrace,fibreTrace,w]
  rw [bianchi,bianchi,partial_germ_eq v,div_germ (g:=g) EventuallyEq.rfl a]

end Ricci5.LocalMetric.ShiftedSlice
