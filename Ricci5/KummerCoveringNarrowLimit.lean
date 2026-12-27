import Ricci5.KummerCoveringLimits
import Ricci5.KummerCoveringGrid

/-! # Closing the estimate on narrowing annuli -/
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

theorem narrow_limit (w : Run L order p) (W : ∀ i, Probe (w.index i))
    (g : z ∈ Convey.Zone) (j : Flux.Sees p (fun i => .inl (W i)) z)
    (h : Tendsto (fun i => Dial.Annulus.factor (W i)) p (𝓝 0)) :
    ∀ᶠ i in p, satisfied (.inl (W i)) (w.state i) := by
  obtain ⟨X,q,t⟩ := Dial.Annulus.extract p W
  obtain ⟨η,ℓ,_,f,a₀⟩ := Dial.Annulus.ready t g h
  let A i : RingAt (w.index i) := .inl (W i)
  let Y₀ i := center (A i)
  let x₀ i := plane (X i) (Y₀ i)
  let u₀ i := (ink (W i) (Y₀ i)).dilate (Dial.Annulus.factor (W i))
  obtain ⟨v,b₀,c₀,l₀⟩ := grid_limit (Y₀:=Y₀) (grid h z) g.1 j h
  have l₁ : Tendsto u₀ p (𝓝 (Still.stop v)) := l₀
  have l₂ : Tendsto x₀ p (𝓝 (plane q z)) := (t.locations z).limit.comp j
  have l₃ : Tendsto (fun i => Dial.Annulus.area (W i)) p (𝓝 ℓ.2) :=
    (f.limit.comp j).snd_nhds
  have l₄ : Tendsto (fun i => min (tilt (W i)) η) p (𝓝 ℓ.1.1) :=
    (f.limit.comp j).fst_nhds.fst_nhds
  have l₅ := ((vanishes h).pow 2).div_const patch
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_div] at l₅
  have l₆ := annulus_decay w W
  have k := t.regular g
  have r₀ := shell_limit k l₁ l₂ l₃
  have t₀ := narrow_price (u₀:=Still.stop v) b₀ k l₁ l₂ l₃ l₄ l₅ l₆
  have l : 0 ≤ ℓ.2 := ge_of_tendsto' l₃ fun _ => sq_nonneg _
  have e : 0 < shellRadius ℓ.2 (v,plane q z) := Barrier.root_pos (shell_pos k _)
  refine observed_limit (A:=A) (w:=w) ?_ r₀ t₀ e (twisted_drop b₀ c₀ k l _)
  filter_upwards [j.eventually a₀,j.eventually (t.small (vanishes h) z),w.active] with i a d h₀
  obtain ⟨_,o⟩ := t.above i
  exact narrow_observed (W i) h₀ (Flux.centered _) o a.1 a.2.1 a.2.2 d

end Ricci5.Covering
