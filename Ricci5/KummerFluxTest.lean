import Ricci5.KummerFluxCenter
import Ricci5.KummerFluxEstimate

/-! # Testing a reduced Ricci model on the actual observed jet -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
open Tracking
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {N : Reduction.Model D} {e : D} {F : ℕ → Y → D} {δ θ : ℕ → ℝ}

structure Prepared (N : Reduction.Model D) (e : D) where
  cut : D → D
  continuous : Continuous cut
  ready : Reduction.Ready N (cut e)
  dormant : ∀ x t, Dormant (N.input (cut x,t))
  price : ∀ x t, N.price (cut x,t) = N.price (x,t)
  same : ∀ x t v, energy (N.input (cut x,t)) v = energy (N.input (x,t)) v

def ModelEnergy (N : Reduction.Model D) (x : D) (t : ℝ) (q : RingAt a) (U : Tensor) :=
  energy (N.input (x,t)) (fluctuation q U) / Parcel.length q ^ 3

omit [FlatShape] in
theorem cancel (h : 0 < t) (r v : ℝ) : t^2 / r^3 * ((t⁻¹)^2 * v) = v / r^3 := by
  rw [inv_pow]
  field_simp

omit [NormedSpace ℝ D] in
theorem Sees.track {α : ℝ} {B : ℕ → Stage L} {A : ∀ i, RingAt (B i)}
    (o : Sees p A z) (u : Track p 1 α F z e) :
    Tendsto (fun i => F i (center (A i))) p (𝓝 e) := by
  unfold Sees at o
  have l := u.limit.comp o
  exact l

theorem test [FiniteDimensional ℝ D] (m : L.p.m = 1000) (w : Run L order p)
    (A : ∀ i, RingAt (w.index i)) (d : z ∈ Convey.Zone) (o : Sees p A z)
    (k : ∀ i, Parcel.ratio (A i) = r) (j : w.Rate A δ θ)
    (b : Track p 1 L.p.α F z e) (n : Prepared N e) (q : ∀ i y, N.price (F i y,δ i) = θ i) :
    Tendsto (fun i => ModelEnergy N (F i (center (A i))) (δ i) (A i) (w.state i)) p (𝓝 0) := by
  let Y₀ (i : ℕ) := center (A i)
  let P (i : ℕ) := (n.cut (F i (Y₀ i)),δ i)
  let V₀ (i : ℕ) := w.wave A i (Y₀ i)
  obtain ⟨h,u⟩ := w.state_track A d k
  have u₁ := o.track u
  have u₂ := (n.continuous.continuousAt.tendsto.comp (o.track b)).prodMk_nhds j.thin
  have t : Control p N P (w.amplitude A) V₀ (n.cut e) h := by
    refine ⟨n.ready,u₂,u₁,j.light,Eventually.of_forall (w.amplitude_pos A),?_,
      Eventually.of_forall (fun _ => n.dormant _ _)⟩
    simp only [P,n.price,q]
    exact j.cheap
  obtain ⟨v,l⟩ := t.estimate
  have a := (vanishes m w A).mul l
  rw [zero_mul] at a
  refine a.congr (fun i => ?_)
  rw [cancel (w.amplitude_pos _ _)]
  unfold P V₀ Y₀
  rw [n.same,at_center]
  rfl

end Ricci5.Flux
