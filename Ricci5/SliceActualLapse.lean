import Mathlib.Analysis.SpecialFunctions.Sqrt
import Ricci5.SliceNormalSymbols

/-! Schur complement of the full metric in the background
axial-fibre splitting. The lapse used in the horizontal formula
coincides with the lapse used by the Gauss estimates. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

theorem lapse_square {G : CoordinateMatrix (d+1)} (h : G.PosDef) :
    lapse G ^ 2=G 0 0 - (fun i : Fin d => G i.succ 0) ⬝ᵥ sliceShift G := by
  have e := normal_shift h (G *ᵥ Pi.single 0 1)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mulVec,Pi.single_eq_same,Matrix.mulVec_single_one] at e
  have a := metric_diag_pos h.inv 0
  rw [lapse,inv_pow,Real.sq_sqrt a.le]
  exact inv_eq_of_mul_eq_one_left e.symm

theorem shifted_lapse {G : CoordinateMatrix (d+1)} (h : G.PosDef)
    {b : CoordinateSpace d} {l h₀ : ℝ} (mix : ∀ i, G i.succ 0=b i)
    (ax : G 0 0=l^2+h₀) :
    sliceShift G=(tangents G)⁻¹ *ᵥ b ∧
    lapse G ^ 2=l^2+h₀-dualPair (tangents G) b b := by
  have q : (fun i : Fin d => G i.succ 0)=b := funext mix
  have k : sliceShift G=(tangents G)⁻¹ *ᵥ b := by rw [sliceShift,q]
  exact ⟨k,by rw [lapse_square h,q,k,ax,dualPair]⟩

theorem no_shift {G : CoordinateMatrix (d+1)} (h : G.PosDef)
    (c : ∀ i : Fin d, G 0 i.succ=0) : sliceShift G=0 ∧ lapse G=Real.sqrt (G 0 0) := by
  have q : (fun i : Fin d => G i.succ 0)=0 :=
    funext fun i => (real_metric_symm h _ _).trans (c i)
  have e : sliceShift G=0 := by rw [sliceShift,q,Matrix.mulVec_zero]
  have f := lapse_square h
  rw [e,dotProduct_zero,sub_zero] at f
  exact ⟨e,by rw [← f,Real.sqrt_sq (lapse_pos h).le]⟩

theorem actual_block (r : RegularAt g x)
    (c : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, g y 0 i.succ=0) :
    Block g (fun y => lapse (g y)) x := by
  have e : (fun y => lapse (g y)) =ᶠ[𝓝 x] fun y => Real.sqrt (g y 0 0) := by
    filter_upwards [r.positive,c] with y a b
    exact (no_shift a b).2
  refine ⟨r,lapse_pos r.at_point,?_,?_,c⟩
  · exact ((r.smooth 0 0).sqrt (metric_diag_pos r.at_point 0).ne').congr_of_eventuallyEq e
  · filter_upwards [r.positive,e] with y a b
    rw [b,← sq,Real.sq_sqrt (metric_diag_pos a 0).le]

end Ricci5.LocalMetric.OrthogonalSlice
