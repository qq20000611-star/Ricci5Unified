import Ricci5.KummerFrozenEvolution

/-! # The nonlocal frozen equation is invariant under Kummer translations and circle reflection -/
set_option maxHeartbeats 230000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

open SliceHeat
variable {s : Fits S} {p : ℝ × FiveManifold} {R : Tensor → Tensor} {g : G}

namespace Strip
variable (d : Strip S T α f)
include d

theorem equation_iff :
    Equation d.atlas.atlas R F W ↔
      (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧ Evolves d.fits T f (F + R W) W := by
  constructor
  · intro e
    exact ⟨e.zero,d.solves_iff.mp (d.atlas.from_atlas e.solution e.strong d.fraction)⟩
  rintro ⟨z,s,t⟩
  have h := d.solves_iff.mpr ⟨s,t⟩
  refine ⟨d.strong_iff.mpr s,z,?_⟩
  rintro _ ⟨a,j,L,rfl⟩ p l m
  have b := (a.source_adjust L).mp m
  rw [a.op_adjust L (d.atlas.classical h.regular j l b)]
  exact h.equation a j _ l b

theorem transform (u : RegularField T α W) (w : Evolves d.fits T f F W) (g : G) :
    Evolves d.fits T f (act g F) (act g W) := by
  intro a t x m n
  have j := Site.matched g n
  have e : f t x.2 = f t (travel g x).2 := by
    by_cases l : g.toAdd.2 = 0 <;> simp [travel,mirror,l,d.ready.even]
  have h := admissible d.fits (d.ready.band t x.2) d.fraction d.pos
  rw [act_at g n,action_transform (a:=a) (z:=(t,a.chart x)) h d.fraction
    (symmetric d.fits (d.ready.band t x.2) g) u (a.chart.map_source n) m,←j.2,e,w _ t _ m j.1]

theorem equivariant : Equivariant d.atlas.atlas (CapWrite.reaction d.fits f T) act := by
  refine ⟨act_comp,?_⟩
  intro W F j g
  obtain ⟨m,r,t⟩ := d.equation_iff.mp j
  refine d.equation_iff.mpr ⟨?_,r.act d.fraction d.pos g,?_⟩
  · intro x
    change ProductAtlas.response g x (ProductAtlas.Site.base x) (W (0,travel g x)) = 0
    rw [m,map_zero]
  have q := d.transform r t g
  rw [map_add,CapWrite.commutes d.fits d.ready] at q
  exact q

end Strip

end Ricci5.Frozen
