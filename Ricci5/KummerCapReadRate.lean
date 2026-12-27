import Ricci5.KummerCapReadPrice

/-! # Actual time and axial rates commute with the fixed marked pullback -/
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

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

open Recenter (Family Plane)
open BoltFrame (Match material)
variable {u : Plane}

open Kummer.Residual (evald)

omit [FlatShape] in
theorem material_rate {G : ℝ → Bool → C2 → Form C2} {V : Bool → C2 → Form C2}
    (e : ∀ d p, HasDerivAt (fun s => G s d p) (V d p) t) (x : EguchiHanson.Space4) :
    ALE.Rate (fun s => material (G s) x) (material V x) t := by
  intro i j
  let L := fderiv ℝ (BoltFrame.point false) x
  exact evald (evald (e false (BoltFrame.point false x)) (L (Ricci5.Spatial.unit i)))
    (L (Ricci5.Spatial.unit j))

namespace Regular
variable (h : Regular T S α P₀ U)
include h

theorem mt (b : Tip) (m : t ∈ Ioo 0 T) (r : ℝ) :
    Match (dtField T (field S b U) t r) := by
  intro p k v w
  have e := (model h.fit T b U).time_derivative h.time h.pos m r
  have g := evald (evald (e true (affineChange p)) (fderiv ℂ affineChange p v))
    (fderiv ℂ affineChange p w)
  exact (g.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    (overlap h.fit b U s r p k v w).symm)).unique (evald (evald (e false p) v) w)

theorem mz (b : Tip) (m : t ∈ Icc 0 T) (r : ℝ) :
    Match (slope (field S b U) t r) :=
  (model h.fit T b U).match_slope h.initial.1 m (overlap h.fit b U t) r

theorem mzz (b : Tip) (m : t ∈ Icc 0 T) (r : ℝ) :
    Match (slope (slope (field S b U)) t r) :=
  ((model h.fit T b U).slope_model h.initial.1).match_slope h.second m (h.mz b m) r

end Regular

end Ricci5.CapRead
