import Ricci5.KummerReadingTurning

/-! # The limiting operator on an exterior measurement meeting the transition zone -/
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

open Kummer.CanonicalForm Kummer.CapMetric
open Outside (Above)
open ALE (Spin)
open BaseMetric (lateral)
variable {o : Spin} {η τ : ℝ} {w : C2} {q₀ : ℕ → C2}

variable (d : TurningAt p Q o η τ w q₀)
include d
namespace TurningAt

theorem regular (m : ‖z.2‖ < 2) : 0 < flatNorm (w+lateral z.2) :=
  Horizon.Zone.distant (Eventually.of_forall fun i => (Q i).place m.le)
    d.h.pos (Eventually.of_forall d.up) d.coords

theorem positive (m : ‖z.2‖ < 2) : pos (Twisted.limitLaw ((o,η),τ,w)) z :=
  Twisted.elliptic d.h.band (d.regular m) η τ

theorem state_limit (m : ‖z.2‖ < 2) :
    Track p 1 L.p.α (fun n => (Q n).state) z (Twisted.fixed ((o,η),τ,w) z) := by
  refine Twisted.track (X:=fun n => (Q n).x) (T:=1) (z:=z) AxialFamily.fits d.h
    (σ:=fun n => (Q n).shift) ?_ (separated p Q m) (Eventually.of_forall d.up) d.coords (d.regular m)
  apply d.h.grid ⟨1,Eventually.of_forall fun i => (Q i).delay⟩
  filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with y b
  exact (Q y.1).valid.maps b

theorem control (m : ‖z.2‖ < 2) :
    OperatorBound p 1 L.p.α (fun n => ((Q n).reader c).law) z := by
  have j : (fun n => ((Q n).reader c).law) =
      (fun n => Tracking.law (Q n).state) := funext fun n => (Q n).law_eq
  rw [j]
  exact Tracking.control (Q:=Twisted.fixed ((o,η),τ,w)) (d.state_limit m)

theorem limit (m : ‖z.2‖ < 2) :
    OperatorLimit p 1 (fun n => ((Q n).reader c).law) (Twisted.limitLaw ((o,η),τ,w)) z := by
  have j : (fun n => ((Q n).reader c).law) =
      (fun n => Tracking.law (Q n).state) := funext fun n => (Q n).law_eq
  rw [j]
  exact Tracking.convergence (Q:=Twisted.fixed ((o,η),τ,w)) (d.state_limit m)

end TurningAt

end Probe

end Ricci5.Reading
