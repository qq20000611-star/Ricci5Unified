import Ricci5.KummerEchoClose

/-! # Exact support exclusion for flat probes far from the insertion -/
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

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral)
open Kummer.Terminal Terminal.Mirror
variable {X : ℕ → E} {H : ℕ → E → C2} {q : C2}

theorem zero {A : Stage L} (Q : Probe A) (z : Y) (s : z ∈ slab 1) (h : ‖z.2‖ ≤ 2)
    (t : ∀ f : Focus A, 192*f.mass ≤ f.extent)
    (d : ¬ Q.radius ≤ 48*Q.focus.mass) (U : Tensor) (j : J) :
    component (CapWrite.reaction fits A.path A.T U) j ((Lens.zoom Q.shift Q.radius Q.x).act z) = 0 := by
  let f := Microscope.sample Q.focus Q.shift Q.radius z (Q.valid.maps s)
  let x := Q.x+Q.radius • z.2
  let τ := atTime Q.shift Q.radius z
  have l : 6*f.mass ≤ ρ x := by
    by_contra! k
    have a : Q.radius ≤ ρ x := Q.place h
    have e : 2*(2*Q.radius) ≤ f.extent := by linarith only [t f,k,a,f.positive]
    have m : f.mass/8 ≤ Q.focus.mass := (f.nearby Q.focus (displace Q s h).symm e).1
    apply d
    linarith
  have b := A.valid.ready.band τ (Outside.project x).2
  have p : 0 < ρ x := Q.positive.trans_le (Q.place h)
  have e : 6 * Mark.scale (A.path τ (Outside.project x).2) ≤ ρ x := l
  have a := Outside.no_feedback (x:=x) (t:=τ) fits b e (CapWrite.shifts A.path A.T patch U)
  change component (CapWrite.reaction fits A.path A.T U) j (τ,x) = _
  rw [Outside.component_eq (z:=(τ,x)) p]
  change Outside.frame x (CapWrite.send fits A.path (CapWrite.shifts A.path A.T patch U)
    (τ,Outside.project x)) j = 0
  rw [a,map_zero]
  rfl

theorem silent (Q : ∀ i, Probe (w.index i)) (h : z ∈ Weighted.region b) (u : ¬ closeProbe Q)
    (j : J) : Decays p 1 L.p.α (load w (fun i => .inl (Q i)) (feedback w) j) z := by
  apply Decays.zero.congr
  filter_upwards [joint_fst.eventually (Ultrafilter.eventually_not.mpr u),
    joint_fst.eventually (thin w),joint_snd.eventually self_mem_nhdsWithin,
    joint_snd.eventually (Optics.nearby h)] with y l t s d
  have k := zero (Q y.1) y.2 s d.le t l (w.U y.1) j
  change 0 = (Q y.1).radius^2*((Q y.1).gain c * _)
  exact ((congrArg (fun x => (Q y.1).radius^2*((Q y.1).gain c * x)) k).trans
    (by simp)).symm

end Ricci5.Echo
