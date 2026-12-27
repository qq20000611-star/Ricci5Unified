import Ricci5.FibreGramVariation

/-! The logarithmic volume rate in the coordinate divergence. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

theorem density_connection (h : RegularAt g q) (k : Fin d) :
    (1/2:ℝ)*trace ((g q)⁻¹ * gradM g q k)=∑ i, Γ g q i i k := by
  have u := isUnit_iff_ne_zero.mpr h.at_point.det_pos.ne'
  have a : trace ((g q)⁻¹ * ((C g q k)ᵀ * g q))=trace (C g q k) := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_nonsing_inv _ u,one_mul,trace_transpose]
  have b : trace (C g q k) = ∑ i, Γ g q i i k :=
    Finset.sum_congr rfl fun i _ => fibre_symbol_symm h i k i
  rw [metric_grad h,mul_add,trace_add,a,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ u,one_mul,b]
  ring

def densityRate (g : CoordinateSpace d → CoordinateMatrix d)
    (q : CoordinateSpace d) (i : Fin d) :=
  (1/2:ℝ)*trace ((g q)⁻¹ * gradM g q i) * Real.sqrt (g q).det

theorem density_vectorDiv (h : RegularAt g q) (W : CoordinateSpace d → CoordinateSpace d) :
    (∑ i, (D (fun y => W y i) i q * Real.sqrt (g q).det + W q i * densityRate g q i)) /
        Real.sqrt (g q).det = vectorDiv g W q := by
  have n := Real.sqrt_pos.mpr h.at_point.det_pos
  rw [div_eq_iff n.ne']
  simp only [densityRate,density_connection h,vectorDiv,Finset.sum_add_distrib,
    add_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem time_line {f : CoordinateSpace d → ℝ} (h : DifferentiableAt ℝ f q)
    (i : Fin d) :
    HasDerivAt (fun t : ℝ => f (q+t • (Pi.single i (1:ℝ) : CoordinateSpace d))) (D f i q) 0 := by
  have a : HasDerivAt (fun t : ℝ => q+t • (Pi.single i (1:ℝ) : CoordinateSpace d))
      ((Pi.single i (1:ℝ) : CoordinateSpace d)) 0 := by
    simpa only [id_eq,one_smul] using!
      (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ) : CoordinateSpace d)).const_add q)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq _ a (by simp)

end Ricci5.LocalMetric.ShiftedSlice
