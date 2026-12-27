import Ricci5.KummerCapReadTrace

/-! # The motion of the test weight is differentiable with the correct recorded rates -/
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

theorem dc (m : t ∈ Icc 0 T) (r : ℝ) :
    deriv (area P₀ t) r = ds 0 (Transverse.size P₀) (hold (t,r)) :=
  (area_slope h.family h.fraction h.pos m r).deriv

theorem twice (m : t ∈ Icc 0 T) (r : ℝ) :
    DifferentiableAt ℝ (deriv (area P₀ t)) r := by
  have j := ((fixed (u:=(t,r)) h.family h.fraction h.pos ⟨m,mem_univ _⟩).space 0).near.self_of_nhdsWithin m
  rw [funext (h.dc m)]
  exact (vertical_rate (p:=0) (t:=t) (r:=r) j).differentiableAt

omit h in
theorem rate_time (b : Tip) (t r : ℝ) :
    (record P₀ T S U b).t (t,r) = rate T (Transverse.size P₀) (hold (t,r)) := by
  simp only [record,rate,area,Transverse.size,BaseMetric.period,hold,Function.comp_apply,
    height,flat.symm_apply_apply]

theorem area_time (b : Tip) (m : t ∈ Ioo 0 T) (r : ℝ) :
    HasDerivAt (fun s => area P₀ s r) ((record P₀ T S U b).t (t,r)) t := by
  have a := Ioo_subset_Icc_self m
  have e := ((fixed (u:=(t,r)) h.family h.fraction h.pos ⟨a,mem_univ _⟩).smooth.self_of_nhdsWithin a).time
  have l : DifferentiableWithinAt ℝ (fun s => area P₀ s r) (Icc 0 T) t := by
    simpa only [Transverse.size,BaseMetric.period,hold,Function.comp_apply,height,
      flat.symm_apply_apply,area] using! e
  exact l.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds m.1 m.2)

end Regular

end Ricci5.CapRead
