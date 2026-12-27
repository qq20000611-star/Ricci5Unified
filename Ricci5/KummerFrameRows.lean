import Ricci5.KummerWeightedComparison

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Bounds for a complex triangular frame and its dual obtained from
the squared lengths of the two dual basis vectors. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight HodgeAffine

theorem frame_op_bound (F : Frame) {B : ℝ} (hB : 0 < B)
    (a : realSquare (F.dual (1,0)) ≤ B) (b : realSquare (F.dual (0,1)) ≤ B) :
    ‖F.tangent‖ ≤ 2*Real.sqrt B ∧ ‖F.dual‖ ≤ 2*Real.sqrt B := by
  simp [Frame.dual_apply,realSquare,Complex.normSq_eq_norm_sq] at a b
  have base : ‖F.base‖ ≤ Real.sqrt B := (Real.le_sqrt (norm_nonneg _) hB.le).mpr a
  have shear : ‖F.shear‖ ≤ Real.sqrt B := by
    apply (Real.le_sqrt (norm_nonneg _) hB.le).mpr
    linarith only [b,sq_nonneg ‖F.fibre‖]
  have fibre : ‖F.fibre‖ ≤ Real.sqrt B := by
    apply (Real.le_sqrt (norm_nonneg _) hB.le).mpr
    linarith only [b,sq_nonneg ‖F.shear‖,sq_nonneg ‖F.fibre‖]
  have zero : ‖(0:ℂ)‖ ≤ Real.sqrt B := by rw [norm_zero]; exact Real.sqrt_nonneg _
  have row {u v : ℂ} (hu : ‖u‖ ≤ Real.sqrt B) (hv : ‖v‖ ≤ Real.sqrt B) (w : C2) :
      ‖u*w.1 + v*w.2‖ ≤ 2*Real.sqrt B*‖w‖ := by
    have fst : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have snd : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,two_mul,add_mul]
    exact add_le_add
      (mul_le_mul hu fst (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_le_mul hv snd (norm_nonneg _) (Real.sqrt_nonneg _))
  constructor
  · apply F.tangent.opNorm_le_bound (by positivity)
    intro w
    rw [Frame.tangent_apply,Prod.norm_def]
    exact max_le (by simpa using row base zero w) (row shear fibre w)
  · apply F.dual.opNorm_le_bound (by positivity)
    intro w
    rw [Frame.dual_apply,Prod.norm_def]
    exact max_le (row base shear w) (by simpa using row zero fibre w)

end Ricci5.Kummer.RealGeometry
