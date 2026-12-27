import Ricci5.KummerCapReadInputs
import Ricci5.KummerSliceHeatRead
import Ricci5.KummerProductAtlasSolvable

/-! # The actual first-order section bounds supply all material reader hypotheses -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

structure FirstData (L : Prefixes ι T) (α : ℝ) (W : ι → Tensor) : Prop where
  value : Estimates L α (fun i => views (W i))
  space : Estimates L α (fun i => axial (views (W i)))
  derivative : ∀ i, Spatial T (views (W i))

theorem of_family (h : Admissible T α U) (w : Family L h.atlas.atlas W) :
    FirstData L α W := by
  have t (a : Site) (z : Y) (m : z.2 ∈ a.chart.target) (u : z ∈ slab T) (c : J) :
      FirstOrder L α (fun i => views (W i) a c) z :=
    w.read (h.atlas.adjusted (ContinuousLinearEquiv.refl ℝ E) (h.mem a))
      (((localFrame U a).target_adjust _).mpr ((localFrame U a).target.mpr m)) u c
  exact ⟨fun a z m u c => (t a z m u c).value,
    fun a z m u c => (t a z m u c).space 0,
    fun i a z m u c => (t a z m u c).near.self_of_nhdsWithin u i⟩

variable (h : FirstData L α W) {P₀ : BaseMetric.Path}
  (p₀ : Transverse.Thin T α P₀) (fit : Collar.Fits S) (k : Fraction α) (e : 0 < T)
  (m : z ∈ slab T)
include h p₀ fit k e m

theorem FirstData.body (b : Tip) :
    Transverse.Tested L α (Transverse.size P₀) (fun i => lift (field S b (W i))) z :=
  h.value.tested p₀ fit k e m (fun _ => model fit _ _ _) (fun l t _ => overlap fit b (W l) t)

theorem FirstData.tangent (b : Tip) :
    Transverse.Tested L α (Transverse.size P₀) (fun i => lift (slope (field S b (W i)))) z :=
  h.space.tested p₀ fit k e m
    (fun i => (model fit _ _ _).slope_model (h.derivative i))
    (fun i t u => (model fit T b (W i)).match_slope (h.derivative i) u (overlap fit b (W i) t))

end Ricci5.CapRead
