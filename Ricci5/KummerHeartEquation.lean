import Ricci5.KummerHeartLaw

/-! # Exact rescaled equation on local unit time intervals -/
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

theorem maps :
    ∀ᶠ i in p, (zoom (σ i) (scale f i) (CapLens.center (scale f i) 0 (base f i))).Inside
      1 (w.index i).T z := by
  obtain ⟨D,h,K,l,v⟩ := Filter.mem_prod_iff.mp m.timed.maps
  filter_upwards [h] with i b
  filter_upwards [l] with y u
  exact @v (i,y) ⟨b,u⟩

theorem equation (h : z.1 ∈ Ioo 0 1) (i₀ : Tip) (d₀ : Bool) (j : J) :
    ∀ᶠ i in p, Horizon.eval (packet f σ z i₀ d₀ i)
      (fun l => field w σ f i₀ d₀ l i) j z =
        scale f i^2 * gain c f i * Reframe.record (scale f i) i₀ d₀ (rhs w.toArchive i)
          (atTime (σ i) (scale f i) z) (angle (base f i) (scale f i) z) (lateral z.2) j := by
  filter_upwards [entry w f (lateral z.2),m.maps,m.timed.center,m.timed.pos] with i q l u a
  let r := scale f i
  let y := (zoom (σ i) r (CapLens.center r 0 (base f i))).act z
  let A := w.index i
  let B := Frozen.model fits (actual (f i) (σ i) r z)
  let W := carry r i₀ d₀ B
  let U := carry r i₀ d₀ (w.U i)
  have b := clear a (base f i) q.1
  have k : ∀ j, Smooth A.T (U j) y :=
    carry_smooth b (w.reply i).regular L.p.holder A.cut.pos u
  have k₀ : ∀ j, Smooth A.T (W j) y :=
    carry_smooth b (Core.frozen_regular (A.valid.ready.band _ _) L.p.holder A.cut.pos)
      L.p.holder A.cut.pos u
  let G := view 1 (σ i) r (base f i) i₀ d₀ B
  refine (Horizon.eval_eq (layer G) (ProductAtlas.raise G) h
    (U:=fun c => field w σ f i₀ d₀ c i) (fun c => Lens.inspect_smooth (k c) l _) j).trans ?_
  refine (Lens.scale_heat k k₀ l one_pos m.timed.member (gain c f i) j).trans ?_
  have d := action a (base f i) i₀ d₀ q.1 (w.reply i) u
  change ProductAtlas.heat A.T U (layer W) (ProductAtlas.raise W) y =
    live (carry r i₀ d₀ (rhs w.toArchive i)) y at d
  rw [d,mul_comm (gain c f i)]
  change _ * live _ (_,CapLens.center r 0 _ + r • z.2) _ = _
  rw [position a,Reframe.carry_at a]
  rfl

end Stamp

end Ricci5.Heart
