import Ricci5.KummerDialCompact

/-! # Full interior-side estimate throughout the annuli with slow phase variation -/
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

variable (run : Parcel.Run L c p) (W : ∀ i, Probe (run.index i))

theorem rate (k : 2*2+(c+1) ≤ (L.p.m:ℝ)*3)
    (h : Tendsto (fun i => factor (W i)) p (𝓝 0)) :
    run.Rate (fun i => .inl (W i)) (fun i => factor (W i))
      (fun i => factor (W i)^2 * area (W i)^2) := by
  refine ⟨outer_weight run W,h,?_⟩
  have u := (drop k run.small (fun i => (W i).focus)).mul_const (((shrink L)⁻¹)^2)
  rw [zero_mul] at u
  apply squeeze_zero' _ (Eventually.of_forall fun i => expense (W i) run.exponent) u
  filter_upwards with i
  exact mul_nonneg (inv_nonneg.mpr (Parcel.positive _ _).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem decay (m : z ∈ Convey.Zone) (k : 2*2+(c+1) ≤ (L.p.m:ℝ)*3)
    (h : Tendsto (fun i => factor (W i)) p (𝓝 0)) :
    run.Decay (fun i => .inl (W i)) z (fun i => factor (W i)) := by
  obtain ⟨X,q,t⟩ := extract p W
  obtain ⟨η,r,u,v,a⟩ := ready t m h
  have e : run.Validated (fun i => .inl (W i)) z Reduction.annulus (fun i => label (W i) η (X i))
      (fun i => factor (W i)) := by
    filter_upwards [Parcel.Run.zone (p:=p) m,a,t.small (vanishes h) z] with y d b l U N f
    obtain ⟨b₀,o⟩ := t.above y.1
    exact test (W y.1) f d o b.1 b.2.1 b.2.2 l
  exact e.decay m (r:=1) (fun _ => rfl) (rate run W k h) v
    (Reduction.ring_ready u) (Eventually.of_forall fun _ => rfl)

end Annulus

end Ricci5.Dial
