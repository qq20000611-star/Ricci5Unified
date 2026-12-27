import Ricci5.KummerCoveringStage

/-! # Converting rescaled price measurements to pointwise sign estimates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

def rawValue (q : RingAt a) (U : Tensor) (z : Y) :=
  decode (live (Parcel.raw q U) ((Parcel.path q).act z))

def Observed (q : RingAt a) (U : Tensor) (z : Y) (s c : ℝ) :=
  ∃ m, View a U ((Parcel.path q).act z).1 (Flux.locate q ((Parcel.path q).act z).2)
      (Parcel.length q * s) m ∧ c = Parcel.length q * m

theorem observed_here {Q : RingAt a} (h : Observed Q U (center Q) s c)
    (d : s*c ≤ heightBound a.l * (Parcel.length Q * s) - 1) :
    satisfied Q U := by
  obtain ⟨m,b,e⟩ := h
  rw [Flux.reconstruct] at b
  apply b.apply
  rwa [e,mul_left_comm,←mul_assoc] at d

theorem observed_negative {Q : RingAt a} (h : Observed Q U (center Q) s c)
    (k : 0 ≤ s) (d : s*c ≤ -1) : satisfied Q U := by
  obtain ⟨m,b,e⟩ := h
  rw [Flux.reconstruct] at b
  apply b.drop (mul_nonneg (Flux.length_pos _).le k)
  rwa [e,mul_left_comm,←mul_assoc] at d

theorem observed_limit {σ δ : ℕ → ℝ}
    (h : ∀ᶠ i in p, Observed (A i) (w.state i) (center (A i)) (σ i) (δ i))
    (k : Tendsto σ p (𝓝 s)) (d : Tendsto δ p (𝓝 c)) (n : 0 < s) (g : s*c ≤ -3) :
    ∀ᶠ i in p, satisfied (A i) (w.state i) := by
  filter_upwards [h,k.eventually (lt_mem_nhds n),
    (k.mul d).eventually (gt_mem_nhds (show s*c < -1 by linarith))]
    with i a b e using observed_negative a (le_of_lt b) (le_of_lt e)

theorem raw_center (q : RingAt a) (U : Tensor) :
    rawValue q U (center q) =
      Epoch.decoder (live (Parcel.raw q U) (moment q,Parcel.origin q)) := by
  rw [rawValue,Flux.reconstruct]
  rfl

theorem bolt_decay (w : Run L order p) (R : ∀ i, Core (w.index i)) :
    Tendsto (fun i => rawValue (.inr (R i)) (w.state i) (center (.inr (R i)))) p (𝓝 0) := by
  simp only [raw_center]
  have j := Safety.cap_zero w.heavy w.small (v:=w.state)
    (fun i => Pond.expanded (w.mem i) rfl) R
  have d := (Epoch.decoder.continuous.tendsto 0).comp j
  rw [map_zero] at d
  exact d

theorem annulus_decay (w : Run L order p) (Q : ∀ i, Probe (w.index i)) :
    Tendsto (fun i => rawValue (.inl (Q i)) (w.state i) (center (.inl (Q i)))) p (𝓝 0) := by
  simp only [raw_center]
  have j := Safety.far_zero w.heavy w.nn w.small (v:=w.state)
    (fun i => Pond.expanded (w.mem i) rfl) Q
  have d := (Epoch.decoder.continuous.tendsto 0).comp j
  rw [map_zero] at d
  exact d

end Ricci5.Covering
