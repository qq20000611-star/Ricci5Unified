import Ricci5.KummerOutsideDescent

/-! # Spatial and temporal smoothness of descended data off the exceptional set -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

theorem Periodic.near (d : Periodic R) (h : Reads A u x) (t : ℝ) :
    live (A.take (descend R)) =ᶠ[𝓝 (t,u)] fun z => live R (z.1,x + (z.2-u)) := by
  have k : Tendsto (fun z : Y => z.2-u) (𝓝 (t,u)) (𝓝 0) := by
    simpa using! (((continuous_snd.sub continuous_const) : Continuous fun z : Y => z.2-u).continuousAt
      (x:=(t,u))).tendsto
  filter_upwards [k.eventually h.around] with y m
  have q := m.live_eq (descend R) y.1
  rw [add_sub_cancel,d.up m.pos] at q
  exact q.symm

theorem smooth_across (m : u ∈ A.chart.target) (n : A.chart.symm u ∈ B.chart.source)
    (k : ContDiffAt ℝ ∞ (live (B.take U)) (t,A.convert B u)) (j : J) :
    ContDiffAt ℝ ∞ (A.take U j) (t,u) := by
  have e := Site.smooth m n
  have l : ContDiffAt ℝ ∞ (fun z : Y => fderiv ℝ (A.convert B) z.2) (t,u) :=
    (e.fderiv_right (by simp)).comp (t,u) contDiffAt_snd
  have v : ContDiffAt ℝ ∞ (fun z : Y => live (B.take U) (z.1,A.convert B z.2)) (t,u) :=
    k.comp (t,u) (contDiffAt_fst.prodMk (e.comp (t,u) contDiffAt_snd))
  apply (assign_smooth l v j).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually
    (A.chart.open_target.eventually_mem m), (A.chart.continuousAt_symm m).tendsto.comp
      continuous_snd.continuousAt.tendsto |>.eventually (B.chart.open_source.eventually_mem n)] with z a b
  exact congrFun (BaseMetric.between a b U z.1) j

theorem Periodic.smooth (d : Periodic R) (k : ∀ j, ContDiff ℝ ∞ (R j))
    (m : u ∈ A.chart.target) (n : blowdown (A.chart.symm u).1 ∈ Kummer.regular)
    (t : ℝ) (j : J) : ContDiffAt ℝ ∞ (A.take (descend R) j) (t,u) := by
  obtain ⟨x,l,e⟩ := project_onto (A.chart.symm u) n
  have y := center l (arc_at _).choose_spec
  have h := y.mem
  rw [e] at h
  apply smooth_across m h
  rw [Site.convert,Function.comp_apply,←e,y.chart]
  apply ContDiffAt.congr_of_eventuallyEq _ (d.near y t)
  have q : ContDiff ℝ ∞ (live R) := contDiff_pi.mpr k
  exact q.contDiffAt.comp _ (by fun_prop)

end Ricci5.Outside
