import Ricci5.ShiftedSliceBackground
import Ricci5.ShiftedSliceResidual

/-! Lie derivative of the metric along a vertical time gauge. In
the moving splitting the mixed term is determined by [χ,ν]. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (lieMetric tangential)
local notation "D" => partialDeriv
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def against (G : CoordinateMatrix (d+1)) (A : CoordinateMatrix (d+1))
    (j : Fin (d+1)) := ∑ i, A i j * normal G i

def bracketNormal (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)) (x : CoordinateSpace (d+1))
    (k : Fin (d+1)) :=
  ∑ i, (χ x i * D (fun y => normal (g y) k) i x -
    normal (g x) i * D (fun y => χ y k) i x)

def verticalBracket (b c : CoordinateSpace d → CoordinateSpace d)
    (p : CoordinateSpace d) (k : Fin d) :=
  ∑ i, (b p i * D (fun q => c q k) i p - c p i * D (fun q => b q k) i p)

theorem bracket_zero (a : ∀ᶠ y in 𝓝 x, χ y 0=0) :
    bracketNormal g χ x 0=0 := by
  simp only [bracketNormal,normal_zero,partial_germ_eq (h:=fun _ => 0) a,
    partialDeriv_const,mul_zero,sub_zero,Finset.sum_const_zero]

theorem bracket_succ (h : RegularAt g (insertSlice z p))
    (a : χ (insertSlice z p) 0=0)
    (r : ∀ k, DifferentiableAt ℝ (fun y => χ y k) (insertSlice z p))
    (k : Fin d) :
    bracketNormal g χ (insertSlice z p) k.succ =
      -D (fun y => χ y k.succ) 0 (insertSlice z p) +
      verticalBracket (restrictedShift g z) (tangential χ z) p k := by
  rw [bracketNormal,Fin.sum_univ_succ,a,normal_zero,zero_mul,one_mul,zero_sub]
  simp only [verticalBracket,tangential,partial_slice (r _),normal_succ_d h]
  simp only [normal_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold restrictedShift; ring

theorem lower_normal_unit {G : CoordinateMatrix (d+1)} (h : G.PosDef)
    (a : lapse G=1) (j : Fin (d+1)) :
    (∑ i, G i j * normal G i)=(Pi.single 0 1 : CoordinateSpace (d+1)) j := by
  have m := congrFun (lower_normal h) j
  rw [a,one_pow] at m
  rw [← m,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [real_metric_symm h i j]

theorem derivative_normal_unit (h : RegularAt g x) (e : ∀ᶠ y in 𝓝 x, depth g y=1)
    (k j : Fin (d+1)) :
    (∑ i, D (fun y => g y i j) k x * normal (g x) i) =
      -(∑ i, g x i j * D (fun y => normal (g y) i) k x) := by
  have b : (fun y => ∑ i, g y i j * normal (g y) i) =ᶠ[𝓝 x]
      fun _ => (Pi.single 0 1 : CoordinateSpace (d+1)) j := by
    filter_upwards [h.positive,e] with y a r
    exact lower_normal_unit a r j
  have u := partial_germ_eq b k
  have r (i) := (h.smooth i j).differentiableAt (by norm_num)
  rw [partialDeriv_const,partial_sum_at (f:=fun i y => g y i j * normal (g y) i)
    (fun i => (r i).mul (normal_diff h i))] at u
  simp only [partial_mul_at (r _) (normal_diff h _),Finset.sum_add_distrib] at u
  exact eq_neg_of_add_eq_zero_left u

theorem lie_against (h : RegularAt g x) (e : ∀ᶠ y in 𝓝 x, depth g y=1)
    (a : ∀ᶠ y in 𝓝 x, χ y 0=0) (j : Fin (d+1)) :
    against (g x) (lieMetric g χ x) j =
      -(∑ i, g x i j * bracketNormal g χ x i) := by
  have s (k) : (∑ i, g x i k * normal (g x) i)=(Pi.single 0 1 : CoordinateSpace (d+1)) k :=
    lower_normal_unit h.at_point e.self_of_nhds k
  have t : ∑ k, D (fun y => χ y k) j x * (∑ i, g x i k * normal (g x) i)=0 := by
    simp only [s]
    change (fun k => D (fun y => χ y k) j x) ⬝ᵥ (Pi.single 0 1)=0
    rw [dotProduct_single,partial_germ_eq (h:=fun _ => 0) a,partialDeriv_const,zero_mul]
  have b (k) :
      (∑ i, (χ x k * D (fun y => g y i j) k x +
        D (fun y => χ y k) i x * g x k j +
        D (fun y => χ y k) j x * g x i k) * normal (g x) i) =
      -(∑ i, χ x k * (g x i j * D (fun y => normal (g y) i) k x)) +
        (∑ i, D (fun y => χ y k) i x * g x k j * normal (g x) i) +
        D (fun y => χ y k) j x * (∑ i, g x i k * normal (g x) i) := by
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
      derivative_normal_unit h e,mul_neg]
  simp only [against,lieMetric,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [b,Finset.sum_add_distrib,t,add_zero,Finset.sum_neg_distrib]
  simp only [bracketNormal,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,neg_sub]
  simp only [mul_comm,mul_left_comm,mul_assoc,sub_eq_add_neg,add_comm]

end Ricci5.LocalMetric.ShiftedSlice
