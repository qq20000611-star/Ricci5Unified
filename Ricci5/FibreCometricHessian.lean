import Ricci5.MetricScaling
import Ricci5.FibreCometricPair

/-! The covariant Hessian of the squared dual norm in an arbitrary
coordinate frame. The correction on the derivative index survives
until the scalar Hessian is taken. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace Bochner
variable {b c : CoordinateSpace d → CoordinateSpace d}

def covHess (g : CoordinateSpace d → CoordinateMatrix d) (f : CoordinateSpace d → ℝ)
    (x : CoordinateSpace d) (i k : Fin d) :=
  D (D f k) i x - ∑ l, Γ g x l i k * D f l x

def scalarLap (g : CoordinateSpace d → CoordinateMatrix d) (f : CoordinateSpace d → ℝ)
    (x : CoordinateSpace d) := ∑ i, ∑ k, (g x)⁻¹ i k * covHess g f x i k

def test (H : CoordinateMatrix d) (v : CoordinateSpace d) : CoordinateSpace d →ₗ[ℝ] ℝ where
  toFun u := contract H u v
  map_add' u w := by simp [contract_dot,add_dotProduct]
  map_smul' r u := by simp [contract_dot,smul_dotProduct]

theorem test_apply (H : CoordinateMatrix d) (v u : CoordinateSpace d) :
    test H v u = contract H u v := rfl

theorem next_grad (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) (i k : Fin d) :
    gradOne g (fun y => gradOne g b y k) q i =
      (fun j => nablaTensor g (gradOne g b) q i k j) +
        ∑ l, Γ g q l i k • gradOne g b q l := by
  funext j
  simp only [gradOne,connOne,nablaTensor,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem sq_hess (h : RegularAt g q) (a : ∀ j, ContDiffAt ℝ 2 (fun y => b y j) q)
    (i k : Fin d) :
    covHess g (pair g b b) q i k =
      2*(contract (g q)⁻¹ (fun j => nablaTensor g (gradOne g b) q i k j) (b q)
         + contract (g q)⁻¹ (gradOne g b q k) (gradOne g b q i)) := by
  have e : D (pair g b b) k =ᶠ[𝓝 q] fun y =>
      2*pair g (fun z => gradOne g b z k) b y := by
    filter_upwards [h.near,eventually_all.mpr fun j =>
      (a j).eventually (by norm_num)] with y hy ay
    exact sq_grad hy (fun j => (ay j).differentiableAt (by norm_num)) k
  have c (j) := (a j).differentiableAt (by norm_num)
  rw [covHess,partial_germ_eq e,partial_scale,pair_grad h (grad_diff h a k) c,
    next_grad,← test_apply,map_add,map_sum]
  have fac (x y : ℝ) : x*(2*y)=2*(x*y) := by ring
  simp only [map_smul,smul_eq_mul,test_apply,sq_grad h c,fac,
    ← Finset.mul_sum]
  ring

end Bochner
end Ricci5.LocalMetric.ShiftedSlice
