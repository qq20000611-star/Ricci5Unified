import Ricci5.KummerCoveringGrid
import Ricci5.KummerCoveringCore

/-! # The cap estimate closes in every collapsing core -/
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

open Dial Dial.Interior
open Microscope (Grid)
open Reading (shrink)

theorem core_limit (w : Run L order p) (R : ∀ i, Core (w.index i)) :
    ∀ᶠ i in p, satisfied (.inr (R i)) (w.state i) := by
  let A i : RingAt (w.index i) := .inr (R i)
  obtain ⟨z,g,j⟩ := Flux.select (B:=w.index) p A
  obtain ⟨o,q,h⟩ := Core.extract p w.small R
  obtain ⟨d,k⟩ : ∃ d, ∀ᶠ i in p, (R i).d = d := by
    by_cases b : ∀ᶠ i in p, (R i).d = true
    · exact ⟨true,b⟩
    exact ⟨false,(Ultrafilter.eventually_not.mpr b).mono fun i t => Bool.eq_false_iff.mpr t⟩
  let Y₀ i := center (A i)
  obtain ⟨v,band,unit,l₀⟩ := grid_limit (Y₀:=Y₀) (Core.window w.small R z) g.1 j
    (ρ₀:=fun i => Interior.factor (R i)) (Grid.inner (fun i => (R i).focus) w.small)
  let u i := (ink (R i) (Y₀ i)).dilate (Interior.factor (R i))
  let x i := Interior.plane (R i) (Y₀ i)
  let y := q + shrink L • lateral z.2
  have l₁ : Tendsto u p (𝓝 (Still.stop v)) := l₀
  have l₂ : Tendsto x p (𝓝 y) := (Interior.place h z).limit.comp j
  have a : Tendsto (fun i => radial ((u i).value,x i)) p (𝓝 (radial (v,y))) :=
    (cap_radius_smooth band y).continuousAt.tendsto.comp (l₁.fst_nhds.prodMk_nhds l₂)
  have c₀ := price_fixed (H:=Meridian.patch d) (F:=radial) (u:=Still.stop v)
    (Meridian.patch_sound band y d) (cap_radius_smooth band y) l₁ l₂ (bolt_decay w R)
  refine observed_limit (A:=A) (w:=w) ?_ a c₀ (cap_radius_pos band y) (cap_drop unit_sign band unit d y)
  filter_upwards [j.eventually (Interior.clear h z),w.active,k] with i m n l
  rw [←l]
  exact core_observed (R i) n (Flux.centered _) m

end Ricci5.Covering
