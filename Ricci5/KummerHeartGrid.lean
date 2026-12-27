import Ricci5.KummerHeartScale

/-! # Freezing the core phase and the ratio of the radii -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

namespace Stamp
variable (m : Stamp w σ f v z)
include m

theorem band : Mark.Band v := Mark.allowed m.direction

theorem grid : Grid p f σ (scale f) 1 z :=
  ⟨m.timed.pos,Grid.inner f w.small,m.delay,m.timed.maps⟩

omit m [FlatShape] in
theorem at_site {D : ℕ → Y → Spin} (k : z ∈ slab 1) (h : Tracking.Track p 1 α D z v) :
    Tendsto (fun i => D i z) p (𝓝 v) := by
  have j : Tendsto (fun _ : ℕ => z) p (𝓝[slab 1] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => k⟩
  exact h.limit.comp (tendsto_id.prodMk j)

theorem current : Tendsto (fun i => phase (f i) (σ i) (scale f i) z) p (𝓝 v) :=
  at_site m.timed.member (m.grid.track m.central)

theorem unit : Mark.scale v = 1 := by rw [Mark.scale,m.direction.1,Real.sqrt_one]

theorem ratio : Tendsto (fun i => scale f i / mass w.toArchive σ (scale f) (base f) z i) p (𝓝 1) := by
  have t := m.band.smooth.continuousAt.tendsto.comp m.current
  rw [m.unit] at t
  have d := t.inv₀ one_ne_zero
  rw [inv_one] at d
  refine d.congr' (Eventually.of_forall fun i => ?_)
  change (Mark.scale (phase (f i) (σ i) (f i).mass z))⁻¹ = _
  rw [normalized,inv_div]
  rfl

end Stamp

end Ricci5.Heart
