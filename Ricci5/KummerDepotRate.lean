import Ricci5.KummerDepotReserve
import Ricci5.KummerDialPowers

/-! # Comparing the extra normalization with the ratio of the two cap scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

def multiplier (F : Focus A) := (A.l^((1:ℝ)/3) * F.size^300)⁻¹

theorem pos_multiplier (F : Focus A) : 0 < multiplier F :=
  inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos A.small _) (pow_pos F.pos _))

theorem reduced (e₀ : L.p.m = 1000) (F : Focus A) :
    multiplier F * (F.mass/F.extent) ≤ L.coef (2*L.U) 1 1 300 * A.l^((2:ℝ)/3) := by
  have b := Setup.rate (d:=1) (e:=1) (w:=300) F.mem A.small
    (mul_pos (by norm_num) L.U_pos) F.positive.le (Dial.upper F)
    (by norm_num) (by rw [e₀]; norm_num)
  simp only [Real.rpow_one,Real.rpow_ofNat] at b
  have r := Real.rpow_pos_of_pos A.small ((1:ℝ)/3)
  have v := F.pos
  have t := F.long
  rw [show multiplier F * (F.mass/F.extent) =
      (F.mass / (F.extent*F.size^300)) / A.l^((1:ℝ)/3) by unfold multiplier; field_simp,
    div_le_iff₀ r,mul_assoc,←Real.rpow_add A.small]
  norm_num
  exact b

theorem gain (e₀ : L.p.m = 1000) (h : Tendsto (fun i => (B i).l) p (𝓝[>] 0))
    (H : ∀ i, Focus (B i)) :
    Tendsto (fun i => multiplier (H i) * ((H i).mass/(H i).extent)) p (𝓝 0) := by
  have d := ((tendsto_nhds_of_tendsto_nhdsWithin h).rpow_const
    (p:=(2:ℝ)/3) (Or.inr (by norm_num))).const_mul (L.coef (2*L.U) 1 1 300)
  rw [Real.zero_rpow (by norm_num),mul_zero] at d
  exact squeeze_zero (fun i => mul_nonneg (pos_multiplier (H i)).le
    (div_nonneg (H i).positive.le (H i).long.le)) (fun i => reduced e₀ (H i)) d

end Ricci5.Depot
