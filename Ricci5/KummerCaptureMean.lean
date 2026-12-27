import Ricci5.KummerCaptureRadial

/-! # Hölder estimates for the preprojection moments on a moving cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Capture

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

open Echo (sizeAt label area direction gauge band narrow integral)

variable (a : Admits w)
include m a

theorem entries (i₀ : Tip) :
    Entries p T L.p.α (Rescaling.mass w σ δ θ z) (area w σ δ θ)
      (fun i y => material (body w σ δ θ i₀ i y)) (fun i => δ i^2*g i) z := by
  intro o l i j
  have h := gauge m
  obtain ⟨d₀,x,v,u₀⟩ := h.sector l
  apply (vertical (i₀:=i₀) m l u₀ v i j).congr
  filter_upwards [m.timed.maps,joint_fst.eventually l,joint_fst.eventually (h.toFrame.shrink l fits.pos),
    joint_fst.eventually a] with y t a₀ b f
  rw [mul_left_comm _ (δ y.1^2) (g y.1)]
  exact Averaging.first (d₀:=d₀)
    (D₀:=δ y.1^2 * rent w σ δ θ g (sizeAt (Rescaling.mass w σ δ θ z) o) z y.1)
    fits (h.pos y.1) a₀.1 b (band w σ δ θ y.1 y.2).pos i j
    (MomentFlow.eligible (w.index y.1) f t i₀ _).1

theorem bound (i₀ : Tip) (L₀ : VolumeRead.Profile) :
    Controlled p T L.p.α (fun i y => 1 * (δ i^2*g i) / ((Rescaling.mass w σ δ θ z) i)^2 *
      integral (Transverse.profile L₀) (area w σ δ θ) (body w σ δ θ i₀) i y) z := by
  apply (gauge m).mean ((gauge m).profile L₀) (entries m a i₀)
  filter_upwards [m.timed.maps,joint_fst.eventually a] with v h f
  exact (MomentFlow.eligible (w.index v.1) f h i₀ _).int
    (band _ _ _ _ _ _).pos (narrow _ _ _ _ _ _) _

end Ricci5.Capture
