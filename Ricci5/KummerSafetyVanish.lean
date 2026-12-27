import Ricci5.KummerSafetySum

/-! # Uniform decay in the central fibre, including at the shrinking bolt -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)} {R : ∀ i, Core (B i)}
    {v : ℕ → Tensor}
variable (e : (L.p.m : ℝ)+1/2 ≤ c+1) (k : 0 ≤ c)
    (m : Tendsto (fun i => (B i).l) p (𝓝[>] 0))
    (h : ∀ i, Convey.Expanded c (B i) (v i) (budget (B i).l))

include e m h
theorem cap_zero (R : ∀ i, Core (B i)) :
    Tendsto (fun i => cap (R i) (v i)) p (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have r := (small.comp m).const_mul (constant L c)
  rw [mul_zero] at r
  apply squeeze_zero_norm' _ r
  filter_upwards with i
  rw [Real.norm_eq_abs]
  change |cap (R i) (v i) j| ≤ constant L c * (budget (B i).l / (B i).l)
  rw [←mul_div_assoc,le_div_iff₀ (B i).small,mul_comm]
  apply (mul_le_mul_of_nonneg_right (core e (R i)) (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap_estimate (h i) (R i) j) (nn _ _)

include k
theorem far_zero (Q : ∀ i, Probe (B i)) :
    Tendsto (fun i => far (Q i) (v i)) p (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have r := (small.comp m).mul_const (total L c)
  rw [zero_mul] at r
  apply squeeze_zero_norm' _ r
  filter_upwards [m.eventually (Ioo_mem_nhdsGT one_pos)] with i w
  rw [Real.norm_eq_abs]
  refine (far_estimate (h i) (Q i) j).trans ?_
  change _ ≤ (budget (B i).l / (B i).l) * total L c
  rw [div_mul_eq_mul_div,le_div_iff₀ (B i).small,mul_assoc,mul_comm _ (B i).l]
  exact mul_le_mul_of_nonneg_left (outer e k w.2.le (Q i)) (pos (B i).small).le

end Ricci5.Safety
