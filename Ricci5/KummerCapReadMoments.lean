import Ricci5.KummerCapReadSource

/-! # Continuity and uniform boundedness of the actual three moments on the cylinder -/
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

namespace Source
variable (h : Source T S α P₀ U)
include h

theorem continuous (b : Tip) (i : Fin 3) :
    ContinuousOn ((record P₀ T S U b).moment i) (strip T) := by
  intro u m
  have e := ((h.measure b (z:=hold u) m.1 i).cont h.fraction).comp
    (f:=hold) hold_cont.continuousWithinAt
    (show MapsTo hold (strip T) (slab T) from fun _ e => e.1)
  simpa only [Recenter.Family.moment,Recenter.Family.area,record,Function.comp_def,
    lift,Transverse.size,BaseMetric.period,hold,height,flat.symm_apply_apply] using! e

theorem bounded (b : Tip) :
    ∃ D : ℝ, ∀ i, ∀ t ∈ Icc 0 T, ∀ r, |(record P₀ T S U b).moment i (t,r)| ≤ D := by
  let K := Icc 0 T ×ˢ Icc (-Real.pi) Real.pi
  have a : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have k : K ⊆ strip T := fun _ v => ⟨v.1,mem_univ _⟩
  choose C j using fun i => a.exists_bound_of_continuousOn ((h.continuous b i).mono k)
  obtain ⟨M,w⟩ := (Set.finite_range C).bddAbove
  refine ⟨M,fun i t m r => ?_⟩
  let s := ((Circle.exp r):ℂ).arg
  have q : Circle.exp s = Circle.exp r := Circle.exp_arg _
  have l : (t,s) ∈ K := ⟨m,abs_le.mp (Complex.abs_arg_le_pi _)⟩
  have e := (j i _ l).trans (w (mem_range_self i))
  simp only [Recenter.Family.moment,Recenter.Family.area,record,q,circle h.fit b U t q,
    Real.norm_eq_abs] at e
  exact e

end Source

end Ricci5.CapRead
