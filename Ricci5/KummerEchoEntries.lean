import Ricci5.KummerEchoVertical
import Ricci5.KummerAveragingComparison

/-! # Hölder domination of every physical component inside the integration band -/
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

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open Averaging (NearBand Entries)
open BoltFrame (material point vector)
variable {o : ℕ → EulerShell} {x : Space4} {i₁ j₁ : Fin 4}

include m
theorem values (i₀ : Tip) :
    Entries p T L.p.α (Rescaling.mass w σ δ θ z) (area w σ δ θ) (fun i y => material (body w σ δ θ i₀ i y)) g z := by
  intro o l i j
  have h := gauge m
  obtain ⟨d₀,x,v,u₀⟩ := h.sector l
  apply (vertical (i₀:=i₀) m l u₀ v i j).1.congr
  filter_upwards [m.timed.maps,joint_fst.eventually l,joint_fst.eventually (h.toFrame.shrink l fits.pos)]
    with y t a b
  exact Averaging.first (d₀:=d₀) (D₀:=rent w σ δ θ g (sizeAt (Rescaling.mass w σ δ θ z) o) z y.1)
    fits (h.pos y.1) a.1 b (band w σ δ θ y.1 y.2).pos i j (inputs w i₀ t θ).1.1

theorem gradients (i₀ : Tip) :
    Entries p T L.p.α (Rescaling.mass w σ δ θ z) (area w σ δ θ) (fun i y => material (slope w σ δ θ i₀ i y)) (fun i => δ i*g i) z := by
  intro o l i j
  have h := gauge m
  obtain ⟨d₀,x,v,u₀⟩ := h.sector l
  apply (vertical (i₀:=i₀) m l u₀ v i j).2.congr
  filter_upwards [m.timed.maps,joint_fst.eventually l,joint_fst.eventually (h.toFrame.shrink l fits.pos),
    raw_smooth m l u₀ v i₀] with y t a b j'
  rw [mul_left_comm _ (δ y.1) (g y.1)]
  exact Averaging.second (d₀:=d₀) (D₀:=rent w σ δ θ g (sizeAt (Rescaling.mass w σ δ θ z) o) z y.1)
    fits (h.pos y.1) a.1 b (band w σ δ θ y.1 y.2).pos i j (eligible w y.1) t j'

end Ricci5.Echo
