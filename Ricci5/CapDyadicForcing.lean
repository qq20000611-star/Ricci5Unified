import Ricci5.CapDyadicError
import Ricci5.CapHolderSum

/-! Summation of the projected right hand side and inversion at the
axial scale. All fields here are divided by the local scale A/a².
The matrix inverse may vary over the axial box. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.Operator
namespace Ricci5.CapMoments
open Ricci5.PeriodMoments
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α C K L X Y : ℝ}
    {e : DyadicError} {n : ℕ} {lam : P → Coeff}

structure MomentBox (S : Set P) (α C K L X Y : ℝ) (e : DyadicError) (n : ℕ) (lam : P → Coeff) where
  A : P → PeriodMatrix
  source : ℕ → P → Coeff
  motion : ℕ → P → Coeff
  defect : ℕ → P → Coeff
  commutator : P → Coeff
  rhs : ∀ x∈S, (A x).mulVec (lam x) =
    -((∑' j, source j x)+(∑' j, motion j x)+(∑' j, defect j x)+commutator x)
  nonsingular : ∀ x∈S, (A x).det≠0
  inverse : ∀ x∈S, ‖(A x)⁻¹‖≤K
  gram : ∀ x∈S, ∀ y∈S, ‖A x-A y‖≤L*dist x y^α
  data : ∀ j, BoxBound S α (source j) (C*Y*ratio e.σ^j)
  moving : ∀ j, BoxBound S α (motion j) (C*(e.slow n*X)*ratio e.σ^j)
  adjoint : ∀ j, BoxBound S α (defect j) (C*X*e.weight n j)
  edge : BoxBound S α commutator (C*X*e.edge n)

def projectionConstant (e : DyadicError) (C K L : ℝ) :=
  (K+K^2*L)*(C/(1-ratio e.σ))

theorem projectionConstant_nonneg (e : DyadicError) (hC : 0≤C) (hK : 0≤K) (hL : 0≤L) :
    0≤projectionConstant e C K L := by
  have pos := sub_pos.mpr (ratio_lt_one e.exponent)
  unfold projectionConstant
  positivity

theorem MomentBox.estimate (m : MomentBox S α C K L X Y e n lam)
    (hC : 0≤C) (hK : 0≤K) (hL : 0≤L) (hX : 0≤X) :
    BoxBound S α lam (projectionConstant e C K L*(Y+e.error n*X)) := by
  let b := fun x => (∑' j, m.source j x)+(∑' j, m.motion j x)+(∑' j, m.defect j x)+m.commutator x
  have eq (x) (hx : x∈S) : lam x=multipliers (m.A x) (b x) := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((m.A x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (m.nonsingular _ hx)))
    rw [m.rhs _ hx,multipliers_eq (m.nonsingular x hx)]
  have geo := hasSum_geometric_of_lt_one (ratio_pos e.σ).le (ratio_lt_one e.exponent)
  have h₁ := BoxBound.sum (geo.mul_left (C*Y)) m.data
  have h₂ := BoxBound.sum (geo.mul_left (C*(e.slow n*X))) m.moving
  have h₃ := BoxBound.sum ((e.sum n).mul_left (C*X)) m.adjoint
  have pos := sub_pos.mpr (ratio_lt_one e.exponent)
  have bound : BoxBound S α b (C/(1-ratio e.σ)*(Y+e.error n*X)) := by
    apply (((h₁.add h₂).add h₃).add m.edge).mono
    have lt : 1≤(1-ratio e.σ)⁻¹ := one_le_inv₀ pos |>.mpr (sub_le_self _ (ratio_pos _).le)
    have err := mul_nonneg (mul_nonneg hC hX) (add_nonneg (e.geometric_nn n) (e.edge_nn n))
    have add := mul_le_mul_of_nonneg_left lt err
    rw [div_eq_mul_inv,DyadicError.error]
    linarith
  have sol := bound.solve hK hL m.nonsingular m.inverse m.gram
  rw [projectionConstant,mul_assoc]
  constructor
  · intro x hx
    rw [eq x hx]
    exact sol.size _ hx
  · intro x hx y hy
    rw [eq x hx,eq y hy]
    exact sol.diff _ hx _ hy

end Ricci5.CapMoments
