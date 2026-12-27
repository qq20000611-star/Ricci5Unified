import Ricci5.KummerA2Potential
import Ricci5.KummerA2ProductRate
import Ricci5.KummerA2Locality
import Ricci5.KummerA2TubePackets

/-! # Full-space regularity and zero extension of the reconstructed jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def rebuildCost := 32 * (tubeCost * packetCost)
theorem rebuildCost_pos : 0 < rebuildCost :=
  mul_pos (by norm_num) (mul_pos tubeCost_pos packetCost_pos)

def whitney (r : Radius) (B : ℝ) (F : Field) := total B (reconstruction r F)
def whitneyCost (B θ : ℝ) := fullCost B 3 θ * rebuildCost

theorem whitneyCost_pos (B : ℝ) {θ : ℝ} (p : Fraction θ) :
    0 < whitneyCost B θ := mul_pos (p.cost _ _) rebuildCost_pos

variable {r : Radius} {T a θ M b B : ℝ} {F : Field} {z : Y} {w : Word}

theorem whitney_past (r : Radius) (f : Past F) (d : 0 < B) (e : z.1 ≤ 0) (w : Word) :
    whitney r B F w z = 0 := by
  refine Eq.trans ?_ (show (∑' _ : ℕ, (0 : ℝ)) = 0 by simp)
  apply tsum_congr
  intro n
  exact product_zero (v:=heatPart F) (fun v => piece_past (scale_pos d n) f v z e) _ w

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem graded : Graded (reconstruction r F) 3 θ (rebuildCost * M) := by
  intro w j b d z
  have m := f.nn
  have c := rebuildCost_pos
  by_cases x : r.ρ z.2 ≤ 3*b
  · have u (v) (l : degree v ≤ 5) :
        |heatPart F b v z| ≤ packetCost * M * b^((3:ℝ)+θ-degree v) := by
      simpa only [heatPart,orders,Nat.cast_ofNat] using f.piece_near l d x
    have a := product_rate (u:=r.χ) d tubeCost_pos.le (mul_nonneg packetCost_pos.le m)
      (fun v l => r.cutoff_estimate l b d z) u j
    simpa only [reconstruction,rebuildCost,orders,Nat.cast_ofNat,mul_assoc] using a
  rw [rebuild_out d f.rough.data (lt_of_not_ge x),abs_zero]
  positivity

theorem rebuild (d : 0 < B) :
    ClassicalOn univ univ (whitney r B F) 3 θ (whitneyCost B θ * M) := by
  rw [whitneyCost,mul_assoc]
  exact f.graded.regular d f.exp.theta (rebuild_coherent r f.rough.data)
    (mul_nonneg rebuildCost_pos.le f.nn)

theorem rebuildSum (d : 0 < B) (l : degree w ≤ 3) : Converges B (reconstruction r F) w :=
  f.graded.sum d f.exp.theta l

theorem axis_agreement (d : 0 < B) (j : z ∈ r.axis) (w : Word) :
    whitney r B F w z = potential B F w z :=
  tsum_congr fun n => rebuild_in (scale_pos d n) f.rough.data
    (show r.ρ z.2 < scale B n by rw [show r.ρ z.2 = 0 from j]; exact scale_pos d n) w
end Weighted

end Ricci5.Kummer.AxisHeat
