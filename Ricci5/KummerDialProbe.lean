import Ricci5.KummerDialCore

/-! # Geometry of an observation based in the regular part -/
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
def place (z : Y) := Q.x + Q.radius • z.2
def time (z : Y) := atTime Q.shift Q.radius z
def ink (z : Y) := normalized Q.focus Q.shift Q.radius z
def factor := Q.radius / Q.focus.extent
def tilt := Q.radius^2 / Q.focus.mass
def area := (Q.focus.mass/Q.radius)^2
def plane (q : C2) (z : Y) := q + lateral z.2

theorem physical (z : Y) :
    Rhythm.line L a.l a.H (time Q z) (place Q z 0) = readAt Q.focus Q.shift Q.radius z := rfl

theorem maps (m : z ∈ slab 1) : time Q z ∈ Icc 0 a.T := Q.valid.maps m

theorem axis (g : Above Q.x b₀ (Q.radius • q)) (z : Y) :
    Above (place Q z) b₀ (Q.radius • plane q z) := by
  have e := g.add (Q.radius • z.2)
  rw [Horizon.displace] at e
  exact e

theorem grid (h : Tendsto (fun i => factor (P i)) p (𝓝 0)) (z : Y) :
    Grid p (fun i => (P i).focus) (fun i => (P i).shift) (fun i => (P i).radius) 1 z := by
  refine ⟨Eventually.of_forall (fun i => (P i).positive),h,
    ⟨1,Eventually.of_forall fun i => (P i).delay⟩,?_⟩
  filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with v m using maps (P v.1) m

theorem vanishes (h : Tendsto (fun i => factor (P i)) p (𝓝 0)) :
    Tendsto (fun i => (P i).radius) p (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun i => (P i).positive.le)
    (Eventually.of_forall fun i => le_div_self (P i).positive.le (P i).focus.long
      (by linarith [(P i).focus.short])) h

end Annulus

end Ricci5.Dial
