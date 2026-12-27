import Ricci5.SliceActualLapse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The spatially varying normal generator and fibre projection in
the original chart, with no constraint on the mixed metric entries. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def normal (G : CoordinateMatrix (d+1)) : CoordinateSpace (d+1) :=
  Fin.cons (1 : ℝ) (-sliceShift G)

def horizontal (G : CoordinateMatrix (d+1)) (v : CoordinateSpace (d+1)) : CoordinateSpace d :=
  fun j => v j.succ + sliceShift G j*v 0

def depth (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) :=
  lapse (g x)

@[simp] theorem normal_zero (G : CoordinateMatrix (d+1)) : normal G 0=1 := rfl
@[simp] theorem normal_succ (G : CoordinateMatrix (d+1)) (j : Fin d) :
    normal G j.succ= -sliceShift G j := rfl

theorem resolve (G : CoordinateMatrix (d+1)) (u v : CoordinateSpace (d+1)) :
    u ⬝ᵥ v = (u ⬝ᵥ normal G)*v 0 + tailCov u ⬝ᵥ horizontal G v := by
  simp only [dotProduct,Fin.sum_univ_succ,normal_zero,normal_succ,tailCov,horizontal,
    mul_neg,Finset.sum_neg_distrib,mul_add,Finset.sum_add_distrib,mul_one,
    ← mul_assoc,← Finset.sum_mul]
  ring

variable {G : CoordinateMatrix (d+1)}

theorem horizontal_lower (h : G.PosDef) (v : CoordinateSpace (d+1)) (i : Fin d) :
    (G *ᵥ v) i.succ=(tangents G *ᵥ horizontal G v) i := by
  have b : ∑ j : Fin d, G i.succ j.succ*sliceShift G j=G i.succ 0 :=
    congrFun (shift_lowers h) i
  simp only [mulVec,dotProduct,Fin.sum_univ_succ,tangents,Matrix.submatrix_apply,horizontal,
    mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,b,add_comm]

theorem lower_normal (h : G.PosDef) :
    G *ᵥ normal G = Pi.single 0 (lapse G^2) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.single_eq_same,OrthogonalSlice.lapse_square h,mulVec,dotProduct,Fin.sum_univ_succ]
    simp only [normal_succ,normal_zero,mul_one,mul_neg,Finset.sum_neg_distrib,dotProduct,
      fun j : Fin d => real_metric_symm h 0 j.succ,sub_eq_add_neg]
  | succ i =>
    rw [horizontal_lower h,show horizontal G (normal G)=0 from by
      funext j; simp [horizontal],mulVec_zero]
    simp

theorem normal_inverse (h : G.PosDef) (k : Fin (d+1)) :
    normal G k = (G⁻¹ k 0)*(lapse G^2) := by
  have e := congrArg (fun v => G⁻¹ *ᵥ v) (lower_normal h)
  rw [mulVec_mulVec,G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec] at e
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using! congrFun e k

theorem depth_diff (h : RegularAt g x) : DifferentiableAt ℝ (depth g) x := by
  have u := (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' 0 0).limit_diff
  have b := metric_diag_pos h.at_point.inv 0
  exact (u.sqrt b.ne').inv (Real.sqrt_pos.mpr b).ne'

theorem normal_diff (h : RegularAt g x) (k : Fin (d+1)) :
    DifferentiableAt ℝ (fun y => normal (g y) k) x := by
  have u := (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' k 0).limit_diff
  apply (u.mul ((depth_diff h).pow 2)).congr_of_eventuallyEq
  exact h.positive.mono fun _ a => normal_inverse a k

end Ricci5.LocalMetric.ShiftedSlice
