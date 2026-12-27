import Ricci5.KummerCapReadProfile

/-! # Taking spatial derivatives on the entire axial line without differentiating coordinate choices -/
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

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

variable {H H' : View} {D : Data}

def Spatial (T : ℝ) (D : Data) :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → ∀ c, SpatialAt (D a c) z

namespace Model
variable (h : Model T S b D H) (u : Spatial T D)
include h u

theorem curve (m : t ∈ Icc 0 T) (l : r ∈ a.map.target) (e : p ∈ affineDomain) (d : Bool) :
    HasDerivAt (fun s => H t s d p)
      (keep S p • block (live (axial D (site b d a)) (t,flat (p,r)))) r := by
  have f : HasDerivAt (fun s => live (D (site b d a)) (t,flat (p,s)))
      (live (axial D (site b d a)) (t,flat (p,r))) r :=
    hasDerivAt_pi.mpr fun c => vertical_rate (u _ (t,_) (place b d e l) m c)
  refine ((block.hasFDerivAt.comp_hasDerivAt r f).const_smul (keep S p)).congr_of_eventuallyEq ?_
  filter_upwards [a.map.open_target.eventually_mem l] with s k
  exact h.chart t m a s k d p e

theorem slope_model : Model T S b (axial D) (slope H) where
  chart t m _ _ l d _ e := (h.curve u m l e d).deriv
  away p k := (h.away p k).mono fun q v t m r d => by
    simp only [slope,v t m,deriv_const']

theorem derivative (m : t ∈ Icc 0 T) (r : ℝ) (d : Bool) (p : C2) :
    HasDerivAt (fun s => H t s d p) (slope H t r d p) r := by
  by_cases k : p ∈ affineDomain
  · exact (h.curve u m (arc_at r).choose_spec k d).differentiableAt.hasDerivAt
  have e := (h.away p k).self_of_nhds t m
  simp only [slope,e,deriv_const']
  exact hasDerivAt_const _ _

end Model

end Ricci5.CapRead
