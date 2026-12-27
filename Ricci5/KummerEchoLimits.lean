import Ricci5.KummerEchoProbe

/-! # Coefficient and equation limits for every normalized observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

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

open Weighted Panel.Stage.Series
variable (w : GroupData (L:=L) e p n)

theorem small (A : ∀ i, RingAt (w.index i)) (b : Bool) :
    negligible w A b (Optics.feedback w) := by
  intro z s j
  rcases alternatives p A with ⟨Q,h⟩|⟨C,h⟩
  · apply (flat_limit (w:=w) Q s j).congr
    filter_upwards [joint_fst.eventually h] with y t
    rw [load,load,t]
  apply (bolt (w:=w) C (Weighted.sub b s) (within s).le j).congr
  filter_upwards [joint_fst.eventually h] with y t
  rw [load,load,t]

theorem sample_limit (w₁ : Batch (L:=L) e p n) (d : Scene L c n) (A : ∀ i, RingAt (w₁.index i))
    (h : ∀ᶠ i in p, (Optics.sample w₁.toArchive A i).initial = b) :
    ∃ Q, Weighted.Sample.Limits p L.p.α (Optics.sample w₁.toArchive A) b Q :=
  Optics.sample_limit w₁ A h (Impulse.small w₁ d A b) (small w₁.toArchive A b)

end Ricci5.Echo
