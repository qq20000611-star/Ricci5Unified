import Ricci5.KummerReadingWeight

/-! # Sharp power of vanishing at the terminal angle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

theorem transverse (x : E) : ρ x ≤ ‖off x‖ := by
  rw [Outer.off_norm]
  simpa only [normal_zero,sub_zero] using! physical.upper x physical.marks.zero_mem

omit [FlatShape] in
theorem base_le (m : t ∈ Ico 0 (duration L)) (x : E) :
    base L t x ≤ Real.sqrt (duration L-t) + |x 0-L.z| := by
  have e : |q L.z (x 0)| ≤ |x 0-L.z| := by
    simpa only [q,sub_self,sub_zero] using q_lip L.z (x 0) L.z
  have a := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at a
  have b := Real.sq_sqrt (sub_nonneg.mpr m.2.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [base_sq m]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (duration L-t)) (abs_nonneg (x 0-L.z))]

omit [FlatShape] in
theorem lead (x : E) (a : ℝ) : |x 0-a| ≤ ‖x-axisPt a‖ := by
  simpa [Real.norm_eq_abs,axisPt,AxisHeat.e] using PiLp.norm_apply_le (x-axisPt a) (0:Ix)

omit [FlatShape] in
theorem normal (x : E) (a : ℝ) : ‖off x‖ ≤ ‖x - axisPt a‖ := by
  simpa [axisPt,Outer.off_axis] using Outer.off_bound (x-axisPt a)

theorem vertex (m : t ∈ Ico 0 (duration L)) (x : E) :
    reach L t x ≤ 2 * (Real.sqrt (duration L-t) + ‖x-axisPt L.z‖) := by
  rw [reach]
  linarith [base_le m x,lead x L.z,transverse x,normal x L.z,Real.sqrt_nonneg (duration L-t)]

theorem local_price (m : t ∈ Ico 0 (duration L)) (d : 0 ≤ c+1)
    (h : 0 < ρ x) (e : ‖off x‖ ≤ physical.ι) :
    weight L c t x ≤ 2^(c+1)*(Real.sqrt (duration L-t)+‖x-axisPt L.z‖)^(c+1) / ‖off x‖ := by
  have j : ρ x = ‖off x‖ := by
    rw [Outer.off_norm] at *
    exact physical.chart x e
  rw [weight,←j,←Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity)]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (reach_pos _ _ h).le (vertex m x) d) h.le

end Ricci5.Reading
