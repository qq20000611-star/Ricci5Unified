import Ricci5.KummerReadingReader

/-! # The normalized PDE in a regular observation cylinder -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Lens (inspectAll)
namespace OuterPoint
variable (h : OuterPoint a t x)

open AxialFamily

omit [FlatShape] in
theorem local_act (A : Y → J → Field) (V : J → Field) (j : J) (z : Y) :
    (coefficients (fun w => layer (A w) w) (fun w => ProductAtlas.raise (A w) w)).act 1 V j z =
      (operator (A z)).act 1 V j z := by
  simp only [Coeff.act,Coeff.principal,Coeff.contract,operator,coefficients]

include h
theorem smooth_bg (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2)
    (v : ALE.Spin) (p : Mark.Band v) (j : J) :
    Smooth a.T (component (Frozen.model AxialFamily.fits v) j) ((locate a t x).act z) :=
  Outside.smooth (BaseMetric.regular AxialFamily.fits L.p.holder a.cut.pos
    (Frozen.constant p _ _)) (h.clear m) (h.maps e) j

theorem action (q : RegularField a.T L.p.α U) (e : z ∈ slab 1)
    (m : ‖z.2‖ ≤ 2) (c : ℝ) (j : J) :
    let y := (locate a t x).act z
    (law a t x).act 1 (read a c t x U) j z =
      (weight L c t x)⁻¹*(span L x)^2 * a.law U y.1 y.2 j := by
  let y := (locate a t x).act z
  have b := a.valid.ready.band y.1 (project y.2).2
  have q₀ : read a c t x U =
      inspectAll (weight L c t x)⁻¹ (start a.T (span L x) t) (span L x) x (component U) := rfl
  dsimp only
  rw [q₀]
  refine Eq.trans (b:=(operator (background a t x z)).act 1
    (inspectAll (weight L c t x)⁻¹ (start a.T (span L x) t) (span L x) x (component U)) j z) (local_act (background a t x) _ _ _) ?_
  exact Lens.scale_act (U:=component U) (W:=a.localMetric y.1 y.2)
    (t:=start a.T (span L x) t) (r:=span L x) (x:=x) (z:=z) (S:=a.T)
    (Outside.smooth q (h.clear m) (h.maps e)) (h.smooth_bg e m _ b)
    (h.inside z) one_pos e (weight L c t x)⁻¹ j

theorem symbol (e : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) :
    pos (law a t x) z := by
  let y := (locate a t x).act z
  have b := a.valid.ready.band y.1 (project y.2).2
  have p : (ProductAtlas.sq (live (background a t x z) z)).PosDef := by
    simp only [background,Lens.live_all,one_smul]
    exact Horizon.positive AxialFamily.fits (h.clear m) b y.1
  exact ProductAtlas.elliptic (G:=fun w => layer (background a t x w) w)
    (B:=fun w => ProductAtlas.raise (background a t x w) w)
    (layer_metric (z:=z) (U:=background a t x z) (T:=1) (fun j => Lens.inspect_smooth (h.smooth_bg e m _ b j)
      (h.inside z) 1) p)

end OuterPoint

end Ricci5.Reading
