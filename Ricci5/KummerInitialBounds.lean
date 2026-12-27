import Ricci5.KummerBalancedVolume
import Ricci5.KummerPrescribedVolume
import Mathlib.Analysis.Real.Pi.Bounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform control of the initial homothety and of the conversion
from a small additive exceptional period to its length parameter. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem initial_uniform_bounds {m : ℝ} (hm : 0 < m) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ ∀ P : BackgroundScale,
      SmallScale P r → c ≤ initialFactor m P ∧ initialFactor m P ≤ C := by
  obtain ⟨V,k,hv,_,h⟩ := actual_volume_formula
  have cont : Continuous (fun x : ℝ => V * (1 + k*x^4)) := by fun_prop
  have near : ∀ᶠ x : ℝ in 𝓝 0, V/2 < V * (1 + k*x^4) :=
    cont.continuousAt.eventually (lt_mem_nhds (by simpa using half_lt_self hv))
  obtain ⟨r,hr,low⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r,Real.sqrt (m/V),Real.sqrt (m/(V/2)),hr,
    Real.sqrt_pos.mpr (div_pos hm hv),Real.sqrt_pos.mpr (div_pos hm (half_pos hv)),?_⟩
  intro P sm
  have small : P.a ∈ ball (0 : ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos P.ha]
    exact sm.1
  have lo : V/2 ≤ actualVolume P := by
    rw [(h P).2.1]
    exact le_of_lt (low small)
  have hi : actualVolume P ≤ V :=
    (actualVolume_lt_reference P).le.trans_eq (h P).1
  exact ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hm.le (actualVolume_positive P) hi),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hm.le (half_pos hv) lo)⟩

theorem areaCoordinate_lipschitz_zero {x : ℝ} (h : x ∈ closedBall (0 : ℝ) (Real.pi/2)) :
    |areaCoordinate x - 1| ≤ |x| := by
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
  have pos : 0 ≤ 1 + x / Real.pi := by
    rw [add_comm 1,← neg_le_iff_add_nonneg,le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_pos,(abs_le.mp h).1]
  have hp : 0 ≤ areaCoordinate x := Real.sqrt_nonneg _
  calc
    _ ≤ |areaCoordinate x - 1| * |areaCoordinate x + 1| :=
      le_mul_of_one_le_right (abs_nonneg _)
        ((le_add_of_nonneg_left hp).trans (le_abs_self _))
    _ = |x / Real.pi| := by
      rw [← abs_mul,mul_comm,← sq_sub_sq,areaCoordinate,Real.sq_sqrt pos,one_pow,add_sub_cancel_left]
    _ ≤ |x| := by
      rw [abs_div,abs_of_pos Real.pi_pos]
      exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])

end Ricci5.Kummer.RealGeometry
