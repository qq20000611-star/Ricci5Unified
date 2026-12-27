import Ricci5.KummerDialPlace

/-! # Reduction of inner source estimates to two scalar growth conditions -/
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
open Reading (shrink)
open AxialFamily (patch)
variable {C : ∀ n, Core (B n)} {d : Bool} {q : C2}
namespace Interior

variable (u₀ : Parcel.Run L c p) (Q : ∀ i, Core (u₀.index i))

def target (i : ℕ) (z : Y) := (ink (Q i) z,plane (Q i) z)

theorem decay (m : z ∈ Convey.Zone)
    (l : Tendsto (u₀.amplitude (fun i => .inr (Q i))) p (𝓝 0))
    (g : Tendsto (fun i => (u₀.amplitude (fun i => .inr (Q i)) i)⁻¹ * factor (Q i)^2) p (𝓝 0)) :
    u₀.Decay (fun i => .inr (Q i)) z (fun i => factor (Q i)) := by
  obtain ⟨o,q,h⟩ := Core.extract p u₀.small Q
  obtain ⟨d,k⟩ : ∃ d, ∀ᶠ i in p, (Q i).d = d := by
    by_cases b : ∀ᶠ i in p, (Q i).d = true
    · exact ⟨true,b⟩
    exact ⟨false,(Ultrafilter.eventually_not.mpr b).mono fun i t => Bool.eq_false_iff.mpr t⟩
  have e : u₀.Validated (fun i => .inr (Q i)) z (Reduction.cap d) (target u₀ Q)
      (fun i => factor (Q i)) := by
    filter_upwards [clear h z,Parcel.Run.zone (p:=p) m,joint_fst.eventually k] with y a b t U N r
    rw [←t]
    exact test (Q y.1) r b.1 a
  obtain ⟨v,u,f⟩ := track (Core.window u₀.small Q z) m.1
  have n : u₀.Rate (fun i => .inr (Q i)) (fun i => factor (Q i)) (fun i => factor (Q i)^2) :=
    ⟨l,Grid.inner (fun i => (Q i).focus) u₀.small,g⟩
  exact e.decay m (r:=(shrink L)⁻¹) (fun _ => rfl) n (f.prod (place h z))
    (Reduction.cap_ready u d) (Eventually.of_forall fun _ => rfl)

end Interior

end Ricci5.Dial
