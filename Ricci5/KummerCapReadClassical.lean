import Ricci5.KummerCapReadRecord

/-! # The cap of a classical product field supplies a complete bolt deck -/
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

theorem transverse (m : t ∈ Icc 0 T) (b : Tip) (r : ℝ) (d : Bool) :
    ContDiff ℝ 2 (field S b U t r d) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have n := model h.fit T b U
  by_cases e : p ∈ affineDomain
  · obtain ⟨a,l⟩ := arc_at r
    have q : ContDiffAt ℝ 2 (fun y : C2 => flat (y,r)) p :=
      flat.contDiff.contDiffAt.comp p (contDiffAt_id.prodMk contDiffAt_const)
    have v : ContDiffAt ℝ 2 (fun y => live ((site b d a).take U) (t,flat (y,r))) p :=
      contDiffAt_pi.mpr fun c => (((h.strong (site b d a) (t,_) (place b d e l) m c).smooth
        |>.self_of_nhdsWithin m).space).comp p (f:=fun y => flat (y,r)) (g:=slice ((site b d a).take U c) t) q
    refine (((keep_smooth S).contDiffAt.of_le (by simp)).smul
      (block.contDiff.contDiffAt.comp p v)).congr_of_eventuallyEq ?_
    filter_upwards [affineDomain_open.eventually_mem e] with y w
    exact n.chart t m _ r l d y w
  refine (contDiffAt_const (c:=(0:Form C2))).congr_of_eventuallyEq ?_
  filter_upwards [n.away p e] with y k
  exact k _ m r d

theorem classical (m : t ∈ Icc 0 T) (b : Tip) (r : ℝ) :
    BoltFrame.Classical (field S b U t r) := by
  refine ⟨overlap h.fit _ _ _ _,h.transverse m b r,?_⟩
  intro d p i j
  simp only [field,get,smul_apply,block_eq,value_sym _ (embed i) (embed j)]

theorem deck (m : t ∈ Icc 0 T) (b : Tip) (r : ℝ) :
    CapTest.Deck (ALE.radius (P₀ t (Circle.exp r))) ((record P₀ T S U b).field (t,r)) :=
  (h.classical m b r).deck (h.family.band _ _)

end Regular

end Ricci5.CapRead
