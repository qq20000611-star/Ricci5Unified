import Ricci5.KummerReadingLarge

/-! # All three exterior coefficient limits and ellipticity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Microscope
open Horizon (State packet fieldJet frozen)
open Tracking (Track)
namespace Probe
variable (q : Probe a)
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)}

theorem flat_positive (z : Y) : pos Horizon.euclidean z := by
  have h := Horizon.pair_const z.2
  exact Tracking.elliptic (Q:=fun _ => frozen) (b:=fun _ => Horizon.standard)
    (z:=z) contDiffAt_const Horizon.definite h.symm

theorem Large.control (d : Large p Q) (m : ‖z.2‖ < 2) :
    OperatorBound p 1 L.p.α (fun n => ((Q n).reader c).law) z := by
  have j : (fun n => ((Q n).reader c).law) =
      (fun n => Tracking.law (Q n).state) := funext fun n => (Q n).law_eq
  rw [j]
  exact Tracking.control (Q:=fun _ => frozen) (d.state_limit m)

theorem Large.limit (d : Large p Q) (m : ‖z.2‖ < 2) :
    OperatorLimit p 1 (fun n => ((Q n).reader c).law) Horizon.euclidean z := by
  have j : (fun n => ((Q n).reader c).law) =
      (fun n => Tracking.law (Q n).state) := funext fun n => (Q n).law_eq
  rw [j]
  exact Tracking.convergence (Q:=fun _ => frozen) (d.state_limit m)

end Probe

end Ricci5.Reading
