import Ricci5.KummerWardAffine

/-! # Every site carries controlled derivatives for the whole state family -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ward

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}
open Lens (zoom inspect)
open Pond (read states)
variable {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {f : I → Field} {α : ℝ} {A B : Site} {y : E}

namespace Available
variable (h : Available d a c M v)
include h

theorem atlas (m : t ∈ Icc 0 a.T) (l : P ∈ A.chart.source) :
    LocalJets d a.T L.p.α v A t P := by
  rcases Pond.place a m P with ⟨q,rfl,rfl⟩|⟨q,rfl,rfl⟩
  · obtain ⟨B,u,n⟩ := Outside.reader q.valid.regular
    exact change a.cut.pos L.p.holder l n.mem (h.flat q n)
  obtain ⟨s,w⟩ := arc_at q.u
  have g := CapLens.inner q.positive q.small.le (q.bound.trans (by norm_num))
  exact change a.cut.pos L.p.holder l (CapRead.entry q.b q.d g w) (h.affine q w)

theorem jets (m : z ∈ slab a.T) (l : z.2 ∈ A.chart.target) (j : J) :
    JetBound d a.T L.p.α (fun i => A.take (v i) j) z := by
  have k := h.atlas (t:=z.1) m (A.chart.map_target l) j
  rwa [A.chart.right_inv l,Prod.mk.eta] at k

theorem at_point (m : t ∈ Icc 0 a.T) (l : P ∈ A.chart.source) (j : J) :
    JetBound d a.T L.p.α (fun i => A.take (v i) j) (t,A.chart P) :=
  h.atlas m l j

end Available

end Ricci5.Ward
