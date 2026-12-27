import Ricci5.KummerDialDecay

/-! # Uniform smallness of the normalization on both families of charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Dial

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}

variable (run : Parcel.Run L c p)
    (P : ∀ i, Probe (run.index i)) (Q : ∀ i, Core (run.index i))

theorem core_weight :
    Tendsto (run.amplitude (fun i => .inr (Q i))) p (𝓝 0) := by
  have l := (Safety.small.comp run.small).const_mul (Safety.constant L c)
  rw [mul_zero] at l
  apply squeeze_zero' (Eventually.of_forall fun i => (run.amplitude_pos _ i).le) _ l
  filter_upwards with i
  change Safety.budget (run.index i).l / (Q i).gain c ≤
    Safety.constant L c * (Safety.budget (run.index i).l / (run.index i).l)
  rw [←mul_div_assoc,div_le_div_iff₀ ((Q i).gain_pos c) (run.index i).small]
  rw [mul_comm (Safety.constant L c),mul_assoc]
  exact mul_le_mul_of_nonneg_left (Safety.core run.heavy _) (run.pos i).le

theorem outer_weight :
    Tendsto (run.amplitude (fun i => .inl (P i))) p (𝓝 0) := by
  have l := (Safety.small.comp run.small).const_mul (Safety.total L c)
  rw [mul_zero] at l
  apply squeeze_zero' (Eventually.of_forall fun i => (run.amplitude_pos _ i).le) _ l
  filter_upwards [run.small.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))]
    with i k
  change Safety.budget (run.index i).l / (Reading.weight L c (P i).t (P i).x)⁻¹ ≤
    Safety.total L c * (Safety.budget (run.index i).l / (run.index i).l)
  rw [div_inv_eq_mul,←mul_div_assoc,le_div_iff₀ (run.index i).small,mul_assoc,
    mul_comm (Safety.total L c),mul_comm _ (run.index i).l]
  exact mul_le_mul_of_nonneg_left (Safety.outer run.heavy run.nn (le_of_lt k) _) (run.pos i).le

end Ricci5.Dial
