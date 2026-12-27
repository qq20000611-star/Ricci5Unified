import Ricci5.KummerProductAtlasParity

/-! # The group preserves parabolic regularity of all tensor fields -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

open AtlasHeat Parametrix

variable {T α : ℝ} {z : Y} {a b : Site} {p : ℝ × FiveManifold} {U W : Tensor}

def slide (g : G) (u : E) : Transition u :=
  ⟨turn g,(turn g).contDiff.contDiffAt,turn g,(turn g).hasFDerivAt.fderiv.symm⟩

theorem take_action (U : Tensor) (g : G) (m : z.2 ∈ a.chart.target) :
    live (a.take (act g U)) z =
      sign g (live ((a.moved g).take U) (z.1,turn g z.2)) := by
  change a.pick (a.chart.symm z.2) (act g U (z.1,a.chart.symm z.2)) =
    sign g ((a.moved g).pick _ (U (z.1,_)))
  rw [act_at g (a.chart.map_target m),(Site.at_target g m).2]

theorem act_transport (U : Tensor) (g : G) {u : E} (m : u ∈ a.chart.target) :
    (slide g u).Transports (a.take (act g U)) ((a.moved g).take U) := by
  filter_upwards [a.chart.open_target.mem_nhds m] with y h t
  change _ = assign (fderiv ℝ (turn g) y) (live _ (t,turn g y))
  rw [(turn g).hasFDerivAt.fderiv]
  exact take_action U g (z:=(t,y)) h

theorem RegularField.act (s : RegularField T α W) (k : Fraction α) (r : 0 < T) (g : G) :
    RegularField T α (ProductAtlas.act g W) := by
  intro a z m e c
  have d := s (a.moved g) (change (turn g) z) (Site.at_target g m).1 e c
  have f := Second.comp (g:=turn g) (z:=z) k (turn g).contDiff.contDiffAt d
  refine ((Second.const (factor g c)).mul f r).congr ?_
  filter_upwards [continuousAt_snd.eventually (a.chart.open_target.mem_nhds m)] with y h
  exact ((congrFun (take_action W g (a:=a) (z:=y) h) c).trans (sign_apply g _ c)).symm

end Ricci5.ProductAtlas
