import Ricci5.KummerA2Equation

/-! # Commutation and causality of the elementary convolutions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F G : Field} {b : ℝ} {i : Dir}

theorem jet_swap {f : Field} (k : Kernel f) (i j : Dir) (w : Word) :
    jet f (i::j::w) = jet f (j::i::w) :=
  pd_comm (smooth_jet k.smooth w) i j

theorem piece_swap (b : ℝ) (F : Field) (i j : Dir) (w : Word) :
    piece b F (i::j::w) = piece b F (j::i::w) := by
  funext z
  unfold piece
  rw [jet_swap bandK.kernel]
  simp only [degree_cons, add_left_comm (cost i) (cost j)]

theorem piece_transfer (p : 0 < b) (f : Data F) (g : Data G)
    (h : Along i F G) (w : Word) :
    piece b F (i::w) = piece b G w := by
  funext z
  rw [piece,piece,jet_cons,degree_cons,pow_add,mul_inv,
    mul_comm ((b ^ cost i)⁻¹),mul_assoc,exchange (bandK.kernel.jet w) f g h p]

theorem piece_last (p : 0 < b) (f : Data F) (g : Data G)
    (h : Along i F G) (w : Word) :
    piece b F (w++[i]) = piece b G w := by
  rw [←piece_transfer p f g h w]
  funext z
  unfold piece
  rw [jet_append,jet_cons,jet_nil,jet_cons,pd_jet bandK.smooth]
  simp [add_comm]

def Past (F : Field) := ∀ z : Y, z.1 < 0 → F z = 0

theorem piece_past (p : 0 < b) (f : Past F) (w : Word) (z : Y) (h : z.1 ≤ 0) :
    piece b F w z = 0 := by
  have a (y : Y) : jet K w y * sample b F z y = 0 := by
    by_cases e : y.1 ∈ window
    · have j := mul_pos (sq_pos_of_pos p) (window_pos e)
      rw [sample,f _ (show z.1 - b^2 * y.1 < 0 by linarith),mul_zero]
    · rw [(bandK.all w).supported y e,zero_mul]
  simp [piece,avg,a]

theorem first_past (p : 0 < b) (f : Past F) (z : Y) (h : z.1 ≤ b^2) :
    approx b F z = 0 := by
  have a (y : Y) : R y * sample b F z y = 0 := by
    by_cases e : y.1 ≤ 1
    · rw [edge_support (Or.inl e),zero_mul]
    · have j := mul_lt_mul_of_pos_left (lt_of_not_ge e) (sq_pos_of_pos p)
      rw [sample,f _ (show z.1 - b^2 * y.1 < 0 by linarith),mul_zero]
  simp [approx,avg,a]

end Ricci5.Kummer.AxisHeat
