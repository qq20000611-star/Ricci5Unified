import Ricci5.FibreRoughBochner

/-! Smoothness and definiteness of the physical squared norm even in
coordinates which are not orthogonal. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace Bochner
variable {b c : CoordinateSpace d → CoordinateSpace d}

theorem det_c2 (h : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q) :
    ContDiffAt ℝ 2 (fun x => (g x).det) q := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  suffices ∀ s : Finset (Fin d), ContDiffAt ℝ 2 (fun y => ∏ i ∈ s, g y (σ i) i) q from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h (σ i) i).mul ih

theorem inv_c2 (h : RegularAt g q) (i j : Fin d) :
    ContDiffAt ℝ 2 (fun x => (g x)⁻¹ i j) q := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply ((det_c2 h.smooth).inv h.at_point.det_pos.ne').mul
  apply det_c2
  intro k l
  by_cases z : k=j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne z]
    exact h.smooth k l

theorem sq_smooth (h : RegularAt g q) (a : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q) :
    ContDiffAt ℝ 2 (pair g b b) q := by
  unfold pair contract
  exact ContDiffAt.sum (s:=Finset.univ) fun i _ => ContDiffAt.sum (s:=Finset.univ)
    fun j _ => (inv_c2 h i j).mul ((a i).mul (a j))

theorem sq_pos (h : RegularAt g q) (ne : b q≠0) : 0<pair g b b q := by
  have c := (Matrix.posDef_iff_dotProduct_mulVec.mp h.at_point.inv).2 ne
  rw [show star (b q)=b q by simp] at c
  rw [pair,contract_dot]
  exact c

theorem sq_nonneg (h : RegularAt g q) (b : CoordinateSpace d → CoordinateSpace d) :
    0≤pair g b b q := by
  by_cases e : b q=0
  · simp [pair,contract,e]
  exact (sq_pos h e).le

theorem zero_of_sq (h : RegularAt g q) (e : pair g b b q=0) : b q=0 :=
  Classical.byContradiction fun a => (sq_pos h a).ne' e

end Bochner
end Ricci5.LocalMetric.ShiftedSlice
