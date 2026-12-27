import Ricci5.KummerCapReadClassical

/-! # Continuity and partial derivatives of the longitudinal area on the physical cylinder -/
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

def hold (u : Plane) : Y := (u.1,flat (0,u.2))
def strip (T : ℝ) : Set Plane := Icc 0 T ×ˢ univ

omit [FlatShape] in
theorem hold_cont : Continuous hold :=
  continuous_fst.prodMk (flat.continuous.comp (continuous_const.prodMk continuous_snd))

omit [FlatShape] in
theorem hold_area (P₀ : BaseMetric.Path) (u : Plane) :
    Transverse.size P₀ (hold u) = area P₀ u.1 u.2 := by
  simp only [Transverse.size,BaseMetric.period,hold,Function.comp_apply,height,
    flat.symm_apply_apply,area]

omit [FlatShape] in
theorem fixed (h : Transverse.Thin T α P₀) (k : Fraction α) (p : 0 < T) (m : u ∈ strip T) :
    Second T α (Transverse.size P₀) (hold u) :=
  h.regular_size k p m.1

omit [FlatShape] in
theorem area_cont (h : Transverse.Thin T α P₀) (k : Fraction α) (p : 0 < T) :
    ContinuousOn (fun u : Plane => area P₀ u.1 u.2) (strip T) := by
  intro u m
  have d := (fixed h k p m).value.zero.cont k
  simpa only [Function.comp_def,hold_area] using! d.comp (f:=hold)
    hold_cont.continuousWithinAt (show MapsTo hold (strip T) (slab T) from fun _ e => e.1)

omit [FlatShape] in
theorem area_slope (h : Transverse.Thin T α P₀) (k : Fraction α) (p : 0 < T)
    (m : t ∈ Icc 0 T) (r : ℝ) :
    HasDerivAt (area P₀ t) (ds 0 (Transverse.size P₀) (hold (t,r))) r := by
  have j := (fixed (u:=(t,r)) h k p ⟨m,mem_univ _⟩).value.near.self_of_nhdsWithin m
  have e := vertical_rate (p:=0) (t:=t) (r:=r) j
  simpa only [Transverse.size,BaseMetric.period,Function.comp_apply,height,
    flat.symm_apply_apply,area,hold] using! e

end Ricci5.CapRead
