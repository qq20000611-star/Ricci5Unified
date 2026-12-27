import Ricci5.FibreTraceDerivative
import Ricci5.FibreLieDerivative
import Ricci5.FibreCommutator

/-! The Bianchi identity used in B2. The Ricci term is calculated
before specializing to Ricci-flat fibres. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

theorem inverse_swap (h : RegularAt g q) (F : Fin d → Fin d → ℝ) :
    (∑ i, ∑ k, (g q)⁻¹ i k * F k i)=∑ i, ∑ k, (g q)⁻¹ i k * F i k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [real_metric_symm h.at_point.inv k i]

theorem trace_symGrad_d (h : RegularAt g q)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q) (j : Fin d) :
    D (fibreTrace g (symGrad g b)) j q / 2 =
      ∑ i, ∑ k, (g q)⁻¹ i k * nablaTensor g (gradOne g b) q j i k := by
  rw [trace_d h (symGrad_diff h a)]
  simp only [nabla_symGrad h a,mul_add,Finset.sum_add_distrib]
  rw [inverse_swap h (nablaTensor g (gradOne g b) q j)]
  ring

theorem bianchi_lie (h : RegularAt g q)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => W y i) q) (j : Fin d) :
    bianchi g (lieMetric g W) q j =
      roughOne g (lowerField g W) q j + ∑ i, fibreRicci g q i j * W q i := by
  rw [bianchi_germ g (lie_eq_near h a),bianchi,trace_symGrad_d h (lower_c2 h a),
    ← contracted_commutator h a]
  simp only [fibreDiv,roughOne,nabla_symGrad h (lower_c2 h a),mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem gauge_corrected (h : RegularAt g q)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => W y i) q)
    (r : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) q)
    (f : ∀ i j, fibreRicci g q i j=0)
    (e : ∀ i, roughOne g (lowerField g W) q i=bianchi g T q i) (j : Fin d) :
    bianchi g (T-(show CoordinateSpace d → CoordinateMatrix d from lieMetric g W)) q j=0 := by
  rw [bianchi_sub h r (lie_diff h a),bianchi_lie h a,e j]
  simp only [f,zero_mul,Finset.sum_const_zero,add_zero,sub_self]

end Ricci5.LocalMetric.ShiftedSlice
