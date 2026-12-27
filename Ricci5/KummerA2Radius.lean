import Ricci5.KummerA2Continuity
import Ricci5.KummerA2Costs

/-! # Transverse radius, annular boxes and the two fractional exponents -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- On a periodic cover one can use the distance to all lifts of the chosen axis. -/
structure Radius where
  ρ : E → ℝ
  R : ℝ
  size : 1 ≤ R
  nn : ∀ x, 0 ≤ ρ x
  bound : ∀ x, ρ x ≤ R
  lip : ∀ x y, ρ y ≤ ρ x + ‖y-x‖

namespace Radius
variable (r : Radius)

def axis := {z : Y | r.ρ z.2 = 0}
def band (s : ℝ) := {x : E | r.ρ x ≤ s}
theorem pos : 0 < r.R := zero_lt_one.trans_le r.size

theorem lipschitz : LipschitzWith 1 r.ρ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := r.lip x y
  rw [norm_sub_rev] at h
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨by linarith [r.lip y x],by linarith⟩

theorem cont : Continuous r.ρ := r.lipschitz.continuous

theorem shift {z y : Y} {h : ℝ} (j : Near z y h) : r.ρ y.2 ≤ r.ρ z.2 + h :=
  (r.lip _ _).trans (by gcongr; exact j.space)

theorem from_axis {z y : Y} {h : ℝ} (s : z ∈ r.axis) (j : Near z y h) : r.ρ y.2 ≤ h := by
  have u : r.ρ z.2 = 0 := s
  simpa only [u,zero_add] using r.shift j
end Radius

/-- `θ = a + β`, where both `a` and the gap `β` are positive. -/
structure Gap (a θ : ℝ) : Prop where
  pos : 0 < a
  gap : a < θ
  lt : θ < 1

namespace Gap
variable {a θ : ℝ} (p : Gap a θ)
include p

theorem alpha : Fraction a := ⟨p.pos,p.gap.trans p.lt⟩
theorem theta : Fraction θ := ⟨p.pos.trans p.gap,p.lt⟩
theorem source : 0 < 1 + θ := p.theta.next
theorem weight : 0 < 1 + θ - a := by linarith [p.gap]
theorem result : 0 < 3 + θ := by linarith [p.source]
end Gap

/-- Width in rescaled variables and outer radius of the annular hypothesis. -/
structure Collar where
  δ₀ : ℝ
  κ : ℝ
  outer : 0 < δ₀
  width : 0 < κ

def Collar.part (s : Collar) := min s.κ (1/2)
theorem Collar.part_pos (s : Collar) : 0 < s.part := lt_min s.width (by norm_num)
theorem Collar.half (s : Collar) : s.part ≤ 1/2 := min_le_right _ _

end Ricci5.Kummer.AxisHeat
