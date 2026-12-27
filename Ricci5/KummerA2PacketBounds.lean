import Ricci5.KummerA2SpatialSlot

/-! # Normalized derivative estimates for the heat packets through parabolic order five -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def kernelCost := upto 5 (fun w => mass (jet K w) 2 / μ₀)
theorem kernelCost_pos : 0 < kernelCost := upto_pos _ _

variable {w : Word} {F : Field} {b M r : ℝ} {z : Y}

theorem piece_bound (d : 0 < b) (c : 0 ≤ M) (j : degree w ≤ 5)
    (e : |avg b (jet K w) F z| ≤ M * b^r * mass (jet K w) 2) :
    |piece b F w z| ≤ kernelCost * M * b^((2:ℝ)+r-degree w) := by
  have m := mass_pos
  have g : mass (jet K w) 2 / μ₀ ≤ kernelCost :=
    upto_le (fun v => mass (jet K v) 2 / μ₀) j
  rw [piece,abs_mul,abs_mul,abs_of_pos (show 0 < b^2/μ₀ by positivity),
    abs_of_pos (show 0 < (b^degree w)⁻¹ by positivity)]
  calc
    _ ≤ b^2 / μ₀ * ((b^degree w)⁻¹ * (M * b^r * mass (jet K w) 2)) := by
      gcongr
    _ = mass (jet K w) 2 / μ₀ * M * b^((2:ℝ)+r-degree w) := by
      rw [Real.rpow_sub d,Real.rpow_add d,Real.rpow_two,Real.rpow_natCast]
      ring
    _ ≤ _ := by gcongr

theorem value_packet (d : 0 < b) (c : 0 ≤ M) (j : degree w ≤ 5)
    (e : ∀ y, |sample b F z y| ≤ M * b^r * size y ^ 2) :
    |piece b F w z| ≤ kernelCost * M * b^((2:ℝ)+r-degree w) :=
  piece_bound d c j ((bandK.kernel.jet w).estimate _ _ F _ e)

theorem diff_packet (d : 0 < b) (c : 0 ≤ M) (f : Data F) (s : HasSpace w)
    (j : degree w ≤ 5)
    (e : ∀ y, |sample b F z y - sample b (freeze F z.2) z y| ≤ M * b^r * size y ^ 2) :
    |piece b F w z| ≤ kernelCost * M * b^((2:ℝ)+r-degree w) :=
  piece_bound d c j (cancelled_slot bandK.kernel f s d z e)

theorem plain_rate (c : 0 ≤ M) (e : ∀ z, |F z| ≤ M) {w : Word} (j : degree w ≤ 5) :
    Rate (heatPart F) w (2 - (degree w : ℝ)) (kernelCost * M) := by
  intro b d z
  have v := value_packet (F:=F) (z:=z) (r:=0) d c j (fun y => by
    rw [Real.rpow_zero,mul_one]
    exact (e _).trans (le_mul_of_one_le_right c (one_le_pow₀ (size_one y))))
  simpa only [add_zero,heatPart] using v

end Ricci5.Kummer.AxisHeat
