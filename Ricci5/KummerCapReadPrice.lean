import Ricci5.KummerCapReadArea

/-! # Local boundedness of the logarithmic speeds on each compact rectangle -/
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

namespace Regular
variable (h : Regular T S α P₀ U)
include h

theorem cont_space (b : Tip) :
    ContinuousOn (record P₀ T S U b).z (strip T) := by
  intro u m
  refine (((fixed h.family h.fraction h.pos m).space 0).zero.cont h.fraction
    |>.comp (f:=hold) hold_cont.continuousWithinAt
      (show MapsTo hold (strip T) (slab T) from fun _ e => e.1)).congr ?_ ?_
  · intro v e
    exact h.dc e.1 v.2
  exact h.dc m.1 u.2

theorem cont_time (b : Tip) :
    ContinuousOn (record P₀ T S U b).t (strip T) := by
  intro u m
  refine ((fixed h.family h.fraction h.pos m).time.cont h.fraction
    |>.comp (f:=hold) hold_cont.continuousWithinAt
      (show MapsTo hold (strip T) (slab T) from fun _ e => e.1)).congr ?_ ?_
  · intro v _
    exact rate_time b _ _
  exact rate_time b _ _

theorem cost {K : Set Plane} {g : Plane → ℝ} (a : IsCompact K)
    (k : K ⊆ strip T) (c : ContinuousOn g (strip T)) :
    ∃ D : ℝ, ∀ u ∈ K, |g u / area P₀ u.1 u.2| ≤ D := by
  have e := c.div (area_cont h.family h.fraction h.pos)
    (fun u _ => (h.family.band u.1 (Circle.exp u.2)).pos.ne')
  simpa only [Real.norm_eq_abs,Pi.div_apply] using! a.exists_bound_of_continuousOn (e.mono k)

end Regular

end Ricci5.CapRead
