import Ricci5.CapHolderSum
import Ricci5.CapTestBasis

/-! Returning to the given coordinates of the inserted multipliers on
an axial box. This uses Hölder continuity only of the insertion frame,
and merely an inverse bound, not its derivatives. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.CapMoments
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α K L W : ℝ}

structure InsertionBasis (S : Set P) (α K L : ℝ) where
  V : P → PeriodMatrix
  rank : ∀ x∈S, (V x).det≠0
  inverse : ∀ x∈S, ‖(V x).transpose⁻¹‖≤K
  variation : ∀ x∈S, ∀ y∈S, ‖(V x).transpose-(V y).transpose‖≤L*dist x y^α

namespace InsertionBasis
variable (p : InsertionBasis S α K L)
def localCoeff (v : P → Coeff) (x : P) := (p.V x).transpose.mulVec (v x)

theorem rankT (x : P) (h : x∈S) : (p.V x).transpose.det≠0 := by
  rw [Matrix.det_transpose]
  exact p.rank x h

theorem recover (v : P → Coeff) (x : P) (hx : x∈S) :
    multipliers (p.V x).transpose (p.localCoeff v x)= -(v x) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((p.V x).transpose.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (p.rankT x hx)))
  rw [multipliers_eq (p.rankT x hx),Matrix.mulVec_neg]
  rfl

theorem transfer {v : P → Coeff} (h : BoxBound S α (p.localCoeff v) W) (hk : 0≤K) (hl : 0≤L) :
    BoxBound S α v ((K+K^2*L)*W) := by
  have u := h.solve (A:=fun x => (p.V x).transpose) hk hl p.rankT p.inverse p.variation
  constructor
  · intro x hx
    have b := u.size x hx
    rw [p.recover v x hx,norm_neg] at b
    exact b
  · intro x hx y hy
    have b := u.diff x hx y hy
    rw [p.recover v x hx,p.recover v y hy,neg_sub_neg,norm_sub_rev] at b
    exact b

end InsertionBasis

end Ricci5.PeriodMoments
