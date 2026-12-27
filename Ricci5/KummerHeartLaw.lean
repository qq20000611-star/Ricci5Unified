import Ricci5.KummerHeartSymbol
import Ricci5.KummerHeartEntry

/-! # Pointwise form of the rescaled Ricci linearization -/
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

open CapRead (site realPoint)
open Lens (inspect_smooth)

theorem at_point (h : 0 < r) (m : dilate r (lateral x) ∈ affineDomain)
    (u : ℝ) (i₀ : Tip) (d₀ : Bool) :
    let y := CapLens.center r 0 u + r • x
    y ∈ {a | lateral (CapLens.frame r a) ∈ affineDomain} ∧
      (CapLens.point i₀ d₀ (CapLens.frame r y)).2 = Circle.exp (u+r*height x) := by
  refine ⟨clear h u m,?_⟩
  rw [position h,CapLens.frame_at h]
  change Circle.exp (height (flat _)) = _
  rw [height,flat.symm_apply_apply]

theorem action (h : 0 < r) (u : ℝ) (i₀ : Tip) (d₀ : Bool)
    (m : dilate r (lateral x) ∈ affineDomain)
    {F W : Tensor} {a₁ : Outside.Modes n} (a₂ : a.Reply F a₁ W) (l : t ∈ Icc 0 a.T) :
    let y := CapLens.center r 0 u + r • x
    let B := carry r i₀ d₀ (Frozen.model fits (a.path t (Circle.exp (u+r*height x))))
    ProductAtlas.heat a.T (carry r i₀ d₀ W) (layer B) (ProductAtlas.raise B) (t,y) =
      live (carry r i₀ d₀ (Core.rhs (i:=a) F W a₁)) (t,y) := by
  intro y B
  let X := CapLens.frame r y
  let j := (arc_at (height X)).choose
  have e : height X ∈ j.map.target := (arc_at _).choose_spec
  let A := site i₀ d₀ j
  have c₀ := clear h u m
  have k : X ∈ A.chart.target := at_site c₀ e _ _
  have g := a₂.localEquation A l (A.chart.map_target k)
  rw [A.chart.right_inv k,show A.chart.symm X = CapLens.point i₀ d₀ X from site_point _ _ _ _,
    (at_point h m u i₀ d₀).2] at g
  have v₀ := a.valid.ready.band t (Circle.exp (u+r*height x))
  exact (heat_site h c₀ e (Frozen.admissible fits v₀ L.p.holder a.cut.pos) a₂.regular
    (Core.frozen_regular v₀ L.p.holder a.cut.pos) L.p.holder l).trans
      (congrArg (assign (CapLens.frame r)) g)

end Ricci5.Heart
