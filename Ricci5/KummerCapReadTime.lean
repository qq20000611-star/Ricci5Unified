import Ricci5.KummerCapReadDerivative

/-! # The time derivative in all affine charts, including one-sided endpoints -/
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

def dtField (T : ℝ) (H : View) : View :=
  fun t r d p => derivWithin (fun s => H s r d p) (Icc 0 T) t

def Temporal (T : ℝ) (D : Data) :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → ∀ c,
    DifferentiableWithinAt ℝ (fun t => D a c (t,z.2)) (Icc 0 T) z.1

namespace Model
variable (h : Model T S b D H) (u : Temporal T D)
include h u

theorem time (m : t ∈ Icc 0 T) (l : r ∈ a.map.target) (e : p ∈ affineDomain) (d : Bool) :
    HasDerivWithinAt (fun s => H s r d p)
      (keep S p • block (live (temporal T D (site b d a)) (t,flat (p,r)))) (Icc 0 T) t := by
  have f : HasDerivWithinAt (fun s => live (D (site b d a)) (s,flat (p,r)))
      (live (temporal T D (site b d a)) (t,flat (p,r))) (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun c => (u _ (t,_) (place b d e l) m c).hasDerivWithinAt
  refine ((block.hasFDerivAt.comp_hasDerivWithinAt t f).const_smul (keep S p)).congr ?_ ?_
  · exact fun s k => h.chart s k a r l d p e
  exact h.chart t m a r l d p e

theorem temporal_model (k : 0 < T) : Model T S b (temporal T D) (dtField T H) where
  chart t m _ _ l d _ e := (h.time u m l e d).derivWithin (uniqueDiffOn_Icc k t m)
  away p j := (h.away p j).mono fun q v t m r d => by
    have f : HasDerivWithinAt (fun s => H s r d q) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (0:Form C2)).congr (fun _ i => v _ i r d) (v t m r d)
    exact f.derivWithin (uniqueDiffOn_Icc k _ m)

theorem time_derivative (k : 0 < T) (m : t ∈ Ioo 0 T) (r : ℝ) (d : Bool) (p : C2) :
    HasDerivAt (fun s => H s r d p) (dtField T H t r d p) t := by
  have q := Ioo_subset_Icc_self m
  have l := (arc_at r).choose_spec
  have a := h.temporal_model u k
  by_cases e : p ∈ affineDomain
  · rw [a.chart _ q _ r l d p e]
    exact (h.time u q l e d).hasDerivAt (Icc_mem_nhds m.1 m.2)
  rw [(a.away p e).self_of_nhds _ q]
  refine (hasDerivAt_const _ (0:Form C2)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds m.1 m.2] with s v
  exact (h.away p e).self_of_nhds _ v r d

end Model

end Ricci5.CapRead
