import Ricci5.KummerEchoSignal

/-! # A quantitative reserve for cap feedback under stronger normalization -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Feedback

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

open Echo
open Kummer.Terminal
open Microscope (HasOrder)
variable {D : ℕ → ℝ}

structure Rate (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (z : Y) (D : ℕ → ℝ) : Prop where
  slow : Tendsto (fun i => D i * (δ i / (anchor w σ δ θ z i).extent)) p (𝓝 0)
  light : Tendsto (fun i => D i * mass w σ δ θ z i) p (𝓝 0)

variable (d : Rate w σ δ θ z D)
include m d
theorem order {s : Slot} {N : ℕ} (h : HasOrder s N) :
    Tendsto (fun i => D i * (δ i / (anchor w σ δ θ z i).extent)^N) p (𝓝 0) := by
  have k := d.slow.mul ((grid m).slow.pow (N-1))
  rw [zero_mul] at k
  apply k.congr'
  filter_upwards with i
  rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by have := h.degree; omega : 1 ≤ N)]

theorem resized {s : Slot} {N : ℕ} (h : HasOrder s N) (j : Fin 3) :
    Decays p T L.p.α (fun i y => D i * (δ i^N/(Rescaling.mass w σ δ θ z i)^2 *
      jet w σ δ θ s i y j)) z := by
  have b := Tracking.translate (z:=z) ((grid m).differentiated h j)
  apply ((Impulse.scalar_zero (order m d h) T L.p.α z).mul b).congr
  filter_upwards [joint_fst.eventually (size m)] with y v
  have l := (anchor w σ δ θ z y.1).long
  rw [Microscope.sampleSlot,Microscope.atPin]
  change _ * L.field _ _ j s (L.b+atTime _ _ y.2,
    angle (angle (θ y.1) (δ y.1) z) (δ y.1) (Tracking.reset z y.2)) * _ = _
  rw [Echo.center,Focus.charge,v,Echo.jet,phaseJet,div_pow]
  field_simp

theorem diff_rate {s : Slot} {N : ℕ} (h : HasOrder s N) (j : Fin 3) :
    Decays p T L.p.α (fun i y => D i * diff w σ δ θ s N i y j) z := by
  have b := ((gauge m).area.inv one_ne_zero).control
  apply ((resized m d h j).mul b).congr
  filter_upwards with y
  rw [Echo.diff,Pi.smul_apply,smul_eq_mul]
  have f := Rescaling.positive w σ δ θ z y.1
  field_simp

end Ricci5.Feedback
