import Ricci5.KummerDialProbe

/-! # The annular expense is dominated by the cubic core scale -/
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

open BaseMetric (lateral height)
open AxialFamily (fits)
open Reading (shrink)
open Outside (Above)
namespace Annulus
variable {P : ∀ i, Probe (B i)} {q q₀ : C2} {b₀ : Tip} {η : ℝ}
    {X : ℕ → C2} {h₀ : ℕ → ℝ}

variable (Q : Probe a)
theorem bounded : Q.focus.mass / Q.radius ≤ (shrink L)⁻¹ :=
  (div_le_iff₀ Q.positive).mpr (Q.valid.far.trans Q.scale)

theorem expense (e : 0 ≤ c+1) :
    (Parcel.amp c (Sum.inl Q))⁻¹ * (factor Q^2 * area Q^2) ≤
      cost c Q.focus * ((shrink L)⁻¹)^2 := by
  have l := Q.positive
  have s := Q.focus.pos
  have h := Q.focus.positive
  have u := Q.focus.long
  have d := Q.valid.regular
  have m := Reading.reach_pos L Q.t d
  have j := Safety.pos a.small
  have b := cost_pos c Q.focus
  have g : Q.focus.size ≤ Reading.reach L Q.t Q.x := le_add_of_nonneg_right d.le
  have v : Q.focus.size^(c+1) / (Reading.reach L Q.t Q.x)^(c+1) ≤ 1 :=
    div_le_one_of_le₀ (Real.rpow_le_rpow s.le g e) (by positivity)
  calc
    _ = cost c Q.focus * ((Q.focus.mass/Q.radius) * (ρ Q.x/Q.radius)) *
        (Q.focus.size^(c+1) / (Reading.reach L Q.t Q.x)^(c+1)) := by
      change (Safety.budget a.l / ((Reading.reach L Q.t Q.x)^(c+1)/ρ Q.x)⁻¹)⁻¹ * _ = _
      unfold factor area cost
      field_simp
    _ ≤ cost c Q.focus * ((Q.focus.mass/Q.radius)*(ρ Q.x/Q.radius)) :=
      mul_le_of_le_one_right (by positivity) v
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (bounded Q)
        ((div_le_iff₀ l).mpr Q.scale) (by positivity) (inv_pos.mpr (Reading.shrink_pos L)).le) b.le

end Annulus

end Ricci5.Dial
