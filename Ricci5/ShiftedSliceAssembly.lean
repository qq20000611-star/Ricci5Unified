import Ricci5.ShiftedSliceMarkedDefect

/-! The positive total metric of Appendix B2, with arbitrary positive
lapse for later use. Its inverse-metric shift is the prescribed field. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

def assemble (m : CoordinateMatrix d) (b : CoordinateSpace d) (n : ℝ) :
    CoordinateMatrix (d+1) :=
  fun i j => Fin.cases
    (Fin.cases (n^2 + (m *ᵥ b) ⬝ᵥ b) (fun k => (m *ᵥ b) k) j)
    (fun a => Fin.cases ((m *ᵥ b) a) (fun k => m a k) j) i

variable {m : CoordinateMatrix d} {n : ℝ} {b : CoordinateSpace d}

@[simp] theorem assemble_tangents :
    tangents (assemble m b n) = m := by ext i j; rfl

@[simp] theorem assemble_cross (i : Fin d) :
    assemble m b n i.succ 0=(m *ᵥ b) i := rfl

@[simp] theorem assemble_shift (a : m.PosDef) : sliceShift (assemble m b n)=b := by
  change (tangents (assemble m b n))⁻¹ *ᵥ (m *ᵥ b)=b
  rw [assemble_tangents,mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr a.det_pos.ne'),one_mulVec]

def tilt (b : CoordinateSpace d) (v : CoordinateSpace (d+1)) : CoordinateSpace d :=
  fun i => v i.succ+b i*v 0

theorem assemble_times (v : CoordinateSpace (d+1)) (i : Fin d) :
    (assemble m b n *ᵥ v) i.succ = (m *ᵥ tilt b v) i := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  change (m *ᵥ b) i * v 0 + ∑ j : Fin d, m i j * v j.succ = _
  simp only [tilt,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,mul_assoc,add_comm]

theorem assemble_time (a : m.PosDef) (v : CoordinateSpace (d+1)) :
    (assemble m b n *ᵥ v) 0=n^2*v 0 + b ⬝ᵥ (m *ᵥ tilt b v) := by
  have e : b ⬝ᵥ (m *ᵥ tilt b v) = (m *ᵥ b) ⬝ᵥ tilt b v := by
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose]
    have t : mᵀ=m := by ext i j; exact real_metric_symm a j i
    rw [t]
  rw [e,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  change (n^2+(m *ᵥ b) ⬝ᵥ b)*v 0 + ∑ i : Fin d, (m *ᵥ b) i*v i.succ = _
  simp only [tilt,dotProduct,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  ring

theorem assemble_quadratic (a : m.PosDef) (v : CoordinateSpace (d+1)) :
    v ⬝ᵥ (assemble m b n *ᵥ v) = (n*v 0)^2 + tilt b v ⬝ᵥ (m *ᵥ tilt b v) := by
  rw [dotProduct,Fin.sum_univ_succ,assemble_time a]
  simp only [assemble_times]
  have f : tilt b v ⬝ᵥ (m *ᵥ tilt b v) =
      (∑ i : Fin d, v i.succ * (m *ᵥ tilt b v) i)+
        v 0 * (b ⬝ᵥ (m *ᵥ tilt b v)) := by
    rw [dotProduct]
    simp only [tilt,add_mul,Finset.sum_add_distrib,dotProduct,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [f]
  ring

theorem assemble_pos (a : m.PosDef) (c : 0<n) : (assemble m b n).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rfl
    · rfl
    · exact a.isHermitian.apply _ _
  · intro v hv
    rw [show star v=v by simp,assemble_quadratic a]
    by_cases h : tilt b v=0
    · have w : v 0≠0 := by
        intro e
        apply hv
        funext i
        cases i using Fin.cases with
        | zero => exact e
        | succ i => simpa [tilt,e] using! congrFun h i
      rw [h,zero_dotProduct,add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero c.ne' w)
    · have b₁ := a.dotProduct_mulVec_pos h
      rw [show star (tilt b v)=tilt b v by simp] at b₁
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) b₁

@[simp] theorem assemble_depth (a : m.PosDef) (c : 0<n) : lapse (assemble m b n)=n := by
  have p := assemble_pos (b:=b) a c
  have z := OrthogonalSlice.lapse_square p
  rw [assemble_shift a] at z
  change lapse (assemble m b n)^2=n^2+(m *ᵥ b) ⬝ᵥ b - (m *ᵥ b) ⬝ᵥ b at z
  rw [add_sub_cancel_right] at z
  nlinarith [lapse_pos p]

end Ricci5.LocalMetric.ShiftedSlice
