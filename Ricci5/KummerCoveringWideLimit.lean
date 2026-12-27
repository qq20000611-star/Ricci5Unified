import Ricci5.KummerCoveringLimits
import Ricci5.KummerCoveringWide
import Ricci5.KummerCoveringFlat

/-! # Uniform closure of both large-scale annular regimes -/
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
open Dial.Annulus
open Outside (Stem)
variable {η β : ℝ} {H : Sheet C2} {u : Stroke} {X : ℕ → C2}

theorem observed_bounded {σ δ : ℕ → ℝ}
    (h : ∀ᶠ i in p, Observed (A i) (w.state i) (center (A i)) (σ i) (δ i))
    (k : Tendsto σ p (𝓝 s)) (d₀ : Tendsto δ p (𝓝 c)) (n : 0 < s)
    (j : Tendsto (fun i => Parcel.length (A i)) p (𝓝 r)) (m : 0 < r) :
    ∀ᶠ i in p, satisfied (A i) (w.state i) := by
  have a : Tendsto (fun i => heightBound (w.index i).l) p atTop :=
    tendsto_atTop_add_const_left _ _ w.small.inv_tendsto_nhdsGT_zero
  have g := a.atTop_mul_pos (mul_pos m n) (j.mul k)
  filter_upwards [h,g.eventually_ge_atTop (s*c+2),
      (k.mul d₀).eventually (gt_mem_nhds (lt_add_one (s*c)))] with i v y b
  exact observed_here v (by linarith [show σ i * δ i < s*c+1 from b])

theorem wide_alternatives {σ δ : ℕ → ℝ} {u₀ : Stroke}
    (h : ∀ᶠ i in p, Observed (A i) (w.state i) (center (A i)) (σ i) (δ i))
    (k : Tendsto σ p (𝓝 (shellRadius 0 (u₀.value,q))))
    (d₀ : Tendsto δ p (𝓝 (price (Bearing.sheet (r^2/patch) 0)
      (capped (r^2/patch) 0) u₀ q 0)))
    (k₀ : 0 < flatNorm q) (j : Tendsto (fun i => Parcel.length (A i)) p (𝓝 r))
    (m : 0 ≤ r) (f : v ∈ Mark.directions) :
    ∀ᶠ i in p, satisfied (A i) (w.state i) := by
  have t : 0 < shellRadius 0 (u₀.value,q) := Barrier.root_pos (shell_pos k₀ _)
  rcases m.eq_or_lt with n|n
  · rw [←n,zero_pow (by norm_num : 2 ≠ 0),zero_div] at d₀
    exact observed_limit (A:=A) (w:=w) h k d₀ t
      (flat_drop (Mark.allowed f) (f.1.trans (one_pow 2).symm) k₀ u₀)
  exact observed_bounded (A:=A) (w:=w) h k d₀ t j n

omit [FlatShape] in
theorem at_point_track {F : ℕ → Y → Stroke} {Y₀ : ℕ → Y} {v : Stroke} {α : ℝ}
    (d : Tracking.Track p 1 α F z v)
    (j : Tendsto (fun i => (i,Y₀ i)) p (joint (p : Filter ℕ) 1 z)) :
    Tendsto (fun i => F i (Y₀ i)) p (𝓝 v) :=
  d.limit.comp j

theorem wide_limit (e : L.p.m = 1000) (w : Run L order p) (W : ∀ i, Probe (w.index i))
    (g : z ∈ Convey.Zone) (j : Flux.Sees p (fun i => .inl (W i)) z)
    (b₀ : Spoke.Wide p W) (h : Tendsto (fun i => (W i).radius) p (𝓝 r))
    (n : 0 ≤ r) (k : Spoke.Chart p W z r) :
    ∀ᶠ i in p, satisfied (.inl (W i)) (w.state i) := by
  obtain ⟨X,q,t,b⟩ := k
  let A i : RingAt (w.index i) := .inl (W i)
  let Y₀ i := center (A i)
  let x₀ i := plane (X i) (Y₀ i)
  let u₀ i := Spoke.scaled (W i) (Y₀ i)
  obtain ⟨v,l⟩ := Spoke.track e g h
  have l₁ : Tendsto u₀ p (𝓝 v) := at_point_track (F:=fun i => Spoke.scaled (W i)) (Y₀:=Y₀) l j
  have l₂ : Tendsto x₀ p (𝓝 (plane q z)) := (t.locations z).limit.comp j
  have l₃ := b₀.light w.small
  have l₄ := (h.pow 2).div_const patch
  have l₅ := annulus_decay w W
  have k₀ := t.regular g
  have r₀ := shell_limit k₀ l₁ l₂ l₃
  have t₀ := wide_price k₀ l₁ l₂ l₃ l₄ l₅
  refine wide_alternatives (A:=A) (w:=w) (r:=r) (u₀:=v) (q:=plane q z)
    ?_ r₀ t₀ k₀ h n (W 0).focus.direction
  · filter_upwards [w.active,j.eventually (Spoke.nearby g h t b),b₀.beyond w.small] with i v n o
    obtain ⟨_,f⟩ := t.above i
    exact wide_observed e (Flux.centered _) o v f n.1 n.2

end Ricci5.Covering
