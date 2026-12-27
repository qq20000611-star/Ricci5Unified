import Ricci5.KummerMeterUniform
import Ricci5.KummerMeterDiagonal

/-! # Two small factors in the chart bounds -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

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

variable {V₀ : ℕ → Tensor} {η : ℕ → ℝ} {e : 0 ≤ c+1}
open Weighted (region)

theorem TestAll.scale (d : TestAll c a U M) (p : 0 < r) :
    TestAll c a (r • U) (r*M) := by
  intro q j
  have h : Optics.forcing c q (r • U) j = r • Optics.forcing c q U j := by
    rw [Optics.forcing,Optics.forcing,map_smul,Pi.smul_apply,smul_comm]
  rw [h]
  constructor
  · intro x m
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left ((d q j).1 x m) p.le
  intro x m y l s h q₀
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul,abs_of_pos p,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((d q j).2 m l h q₀) p.le

theorem Faint.select (d : Faint p B c η V₀) (u : Tendsto (fun i => (B i).l) p (𝓝[>] 0)) :
    ∃ κ : ℕ → ℝ, Tendsto κ p (𝓝 0) ∧
      ∀ᶠ i in p, 0 < κ i ∧ TestAll c (B i) ((κ i * η i)⁻¹ • V₀ i) (κ i) := by
  apply diagonal u (fun i r => TestAll c (B i) ((r * η i)⁻¹ • V₀ i) r)
  intro r h
  filter_upwards [d.uniform (sq_pos_of_pos h)] with i m
  have k := m.scale (inv_pos.mpr h)
  rw [smul_smul,←mul_inv,show r⁻¹*r^2 = r by field_simp] at k
  exact k

end Ricci5.Meter
