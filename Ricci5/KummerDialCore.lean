import Ricci5.KummerDialPowers

/-! # Decay of the normalized source throughout every inner chart -/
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

theorem core_decay (m : z ∈ Convey.Zone) (k : 2*2+(c+1) ≤ (L.p.m:ℝ)*3) :
    run.Decay (fun i => .inr (Q i)) z (fun i => Interior.factor (Q i)) := by
  apply Interior.decay run Q m (core_weight run Q)
  apply (drop k run.small (fun i => (Q i).focus)).congr'
  filter_upwards with i
  let f := (Q i).focus
  change f.mass^3 / (f.extent^2*f.size^(c+1)) / Safety.budget (run.index i).l =
    (Safety.budget (run.index i).l / (f.mass / f.size^(c+1)))⁻¹ * (f.mass / f.extent)^2
  rw [inv_div]
  ring

end Ricci5.Dial
