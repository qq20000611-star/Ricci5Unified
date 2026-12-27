import Ricci5.KummerWardLocal

/-! # Regularity and convergence in the original spacetime charts -/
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

theorem take_cont (A : Site) (j : J) : Continuous (fun U : Tensor => A.take U j) := by
  refine continuous_pi fun z => (continuous_apply j).comp ?_
  exact ((A.pick (A.chart.symm z.2)).toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_apply (z.1,A.chart.symm z.2))

theorem Available.regular (h : Available p a c M v) (u : Tendsto v p (𝓝 U)) :
    RegularField a.T L.p.α U := by
  intro A z l m j
  exact Glass.regular (((take_cont A j).tendsto _).comp u) L.p.holder a.cut.pos
    (h.jets m l j).envelope

theorem Available.limit (h : Available p a c M v) (u : Tendsto v p (𝓝 U))
    (m : z ∈ slab a.T) (l : z.2 ∈ A.chart.target) (j : J) :
    JetLimit p a.T (fun i => A.take (v i) j) (A.take U j) z := by
  have b := (h.jets m l j).converges L.p.holder a.cut.pos m
  have t : Tendsto (fun i => A.take (v i) j) p (𝓝 (A.take U j)) :=
    ((take_cont A j).tendsto _).comp u
  rw [Glass.identified t] at b
  exact b

theorem regular (h : Expanded c a U M) : RegularField a.T L.p.α U :=
  Available.regular (p:=pure ()) (v:=fun _ => U) (Eventually.of_forall fun _ => h)
    tendsto_const_nhds

theorem state (h : U ∈ states L c l M) (m : a.l = l) : RegularField a.T L.p.α U :=
  regular (Pond.expanded h m)

theorem state_jet {X : Type*} [TopologicalSpace X] {w : X → Tensor}
    (h : ∀ x, w x ∈ states L c l M) (b : Continuous w)
    (m : a.l = l) (k : z ∈ slab a.T) (u : z.2 ∈ A.chart.target)
    (j : J) {r : Word} (e : degree r ≤ 2) :
    Continuous (fun x => tower a.T (A.take (w x) j) r z) := by
  refine continuous_iff_ultrafilter.mpr ?_
  intro x p t
  have v : Available p a c M w := Eventually.of_forall fun y => Pond.expanded (h y) m
  exact Glass.converges (f:=fun i => A.take (w i) j)
    ((((take_cont A j).comp b).tendsto x).mono_left t) L.p.holder a.cut.pos k
    (v.jets k u j).envelope e

end Ricci5.Ward
