import Ricci5.KummerProductAtlasPlane

/-! # Local product form of the transition maps and their smoothness -/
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

namespace Site
variable {a b : Site} {p q : FiveManifold} {u v : E}

def change (a b : Site) := b.plane ∘ a.plane.symm
def convert (a b : Site) := b.chart ∘ a.chart.symm

theorem factored (_m : u ∈ a.chart.target) (n : a.chart.symm u ∈ b.chart.source) :
    ∃ k : ℤ, a.convert b =ᶠ[𝓝 u] fun v =>
      flat (a.change b (flat.symm v).1,(flat.symm v).2 + k*(2*Real.pi)) := by
  have g := ((b.source _).mp n).2
  rw [a.back] at g
  obtain ⟨k,h⟩ := Arc.between g
  refine ⟨k,?_⟩
  filter_upwards [(continuous_snd.comp flat.symm.continuous).continuousAt.eventually h]
    with v e
  simp only [convert,change,Function.comp_apply,back,eval]
  exact congrArg (fun w => flat (_,w)) e

theorem overlap (m : u ∈ a.chart.target) (n : a.chart.symm u ∈ b.chart.source) :
    ContDiffAt ℝ ∞ (a.change b) (flat.symm u).1 := by
  have e := ((a.target _).mp m).1
  have h := ((b.source _).mp n).1
  rw [a.back] at h
  exact ((atlas_change_analytic a.member b.member e h).restrict_scalars ℝ).of_le le_top

theorem smooth (m : u ∈ a.chart.target) (n : a.chart.symm u ∈ b.chart.source) :
    ContDiffAt ℝ ∞ (a.convert b) u := by
  obtain ⟨k,h⟩ := factored m n
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  exact flat.contDiff.contDiffAt.comp u (((overlap m n).comp u
    (contDiffAt_fst.comp u flat.symm.contDiff.contDiffAt)).prodMk
      ((contDiffAt_snd.comp u flat.symm.contDiff.contDiffAt).add contDiffAt_const))

theorem at_source (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) :
    ContDiffAt ℝ ∞ (a.convert b) (a.chart p) :=
  smooth (a.chart.map_source m) (by rwa [a.chart.left_inv m])

end Site

end Ricci5.ProductAtlas
