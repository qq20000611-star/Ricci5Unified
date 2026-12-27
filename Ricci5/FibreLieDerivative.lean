import Ricci5.FibreCovector

/-! First-variation Lie tensor, with vector and covector expressions
proved equal from the coordinate metric and the actual connection. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

theorem lower_conn (h : RegularAt g q) (i j : Fin d) :
    connOne g (lowerField g W) q i j =
      ∑ k, firstKind g q k i j * W q k := by
  simp only [connOne,lowerField,Matrix.mulVec,dotProduct,Finset.mul_sum,
    ← lower_gamma h.at_point,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [real_metric_symm h.at_point l k]; ring

theorem grad_lower (h : RegularAt g q)
    (r : ∀ j, DifferentiableAt ℝ (fun y => W y j) q) (i j : Fin d) :
    gradOne g (lowerField g W) q i j =
      ∑ k, (firstKind g q j i k * W q k + g q j k * D (fun y => W y k) i q) := by
  have a (k) := (h.smooth j k).differentiableAt (by norm_num)
  rw [gradOne,lower_conn h]
  change D (fun y => ∑ k, g y j k * W y k) i q - _ = _
  rw [partial_sum_at (f:=fun k y => g y j k*W y k) (fun k => (a k).mul (r k)),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [partial_mul_at (a k) (r k),metric_derivative h]; ring

def symGrad (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) : CoordinateMatrix d :=
  fun i j => gradOne g b q i j + gradOne g b q j i

theorem lie_eq (h : RegularAt g q) (r : ∀ j, DifferentiableAt ℝ (fun y => W y j) q) :
    lieMetric g W q=symGrad g (lowerField g W) q := by
  ext i j
  rw [lieMetric,symGrad,grad_lower h r,grad_lower h r,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [metric_derivative h,firstKind_symmetric h j i k,firstKind_symmetric h i j k,
      real_metric_symm h.at_point k j]
    ring

theorem lie_eq_near (h : RegularAt g q) (r : ∀ i, ContDiffAt ℝ 2 (fun y => W y i) q) :
    lieMetric g W =ᶠ[𝓝 q] symGrad g (lowerField g W) := by
  filter_upwards [h.near,eventually_all.mpr fun i => (r i).eventually (by norm_num)] with y a b
  exact lie_eq a (fun i => (b i).differentiableAt (by norm_num))

theorem symGrad_diff (h : RegularAt g q) (r : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q)
    (i j : Fin d) : DifferentiableAt ℝ (fun y => symGrad g b y i j) q :=
  (grad_diff h r i j).add (grad_diff h r j i)

theorem lie_diff (h : RegularAt g q) (r : ∀ i, ContDiffAt ℝ 2 (fun y => W y i) q)
    (i j : Fin d) : DifferentiableAt ℝ (fun y => lieMetric g W y i j) q :=
  (symGrad_diff h (lower_c2 h r) i j).congr_of_eventuallyEq
    (entry_germ (lie_eq_near h r) i j)

theorem nabla_symGrad (h : RegularAt g q)
    (r : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q) (i j k : Fin d) :
    nablaTensor g (symGrad g b) q i j k =
      nablaTensor g (gradOne g b) q i j k + nablaTensor g (gradOne g b) q i k j := by
  simp only [nablaTensor,symGrad,add_d (grad_diff h r _ _) (grad_diff h r _ _),
    mul_add,Finset.sum_add_distrib]
  ring

end Ricci5.LocalMetric.ShiftedSlice
