import Ricci5.KummerProductAtlasArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Smoothness of lifted angles in the original sphere charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

namespace Arc
variable {a : Arc}

theorem to_chart (c : Circle) (h : Circle.exp t ∈ (chartAt CircleLine c).source) :
    ContDiffAt ℝ ∞ (chartAt CircleLine c ∘ Circle.exp) t := by
  have d := (contMDiffOn_chart (I:=𝓡 1) (n:=∞) (x:=c)).contMDiffAt
    ((chartAt CircleLine c).open_source.mem_nhds h)
  exact contMDiffAt_iff_contDiffAt.mp (d.comp t (contMDiff_circleExp _))

def sine (t : ℝ) (x : Circle) : ℝ := ((x : ℂ) / (Circle.exp t : ℂ)).im

theorem sine_sub (h : x ∈ a.map.source) (z : ℝ) :
    sine z x = Real.sin (a.map x - z) := by
  rw [sine,←Complex.exp_ofReal_mul_I_im,←Circle.coe_exp,Circle.exp_sub,left h]
  rfl

theorem sine_smooth (c : Circle) {w : CircleLine} (k : w ∈ (chartAt CircleLine c).target) (t : ℝ) :
    ContDiffAt ℝ ∞ (sine t ∘ (chartAt CircleLine c).symm) w := by
  have d := (contMDiffOn_chart_symm (I:=𝓡 1) (n:=∞) (x:=c)).contMDiffAt
    ((chartAt CircleLine c).open_target.mem_nhds k)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have f : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun x : Circle => (x : ℂ)) := contMDiff_coe_sphere
  have l := contMDiffAt_iff_contDiffAt.mp ((f _).comp w d)
  exact Complex.imCLM.contDiff.contDiffAt.comp _ (l.div_const _)

theorem from_chart (c : Circle) {w : CircleLine} (k : w ∈ (chartAt CircleLine c).target)
    (h : (chartAt CircleLine c).symm w ∈ a.map.source) :
    ContDiffAt ℝ ∞ (a.map ∘ (chartAt CircleLine c).symm) w := by
  let e := (chartAt CircleLine c).symm
  let z := a.map (e w)
  have q : (sine z ∘ e) w = 0 := by rw [Function.comp_apply,sine_sub h]; simp [z,e]
  have v := Real.contDiffAt_arcsin (n:=∞) (x:=(sine z ∘ e) w) (by rw [q]; norm_num)
    (by rw [q]; norm_num)
  refine (contDiffAt_const (c:=z) |>.add (v.comp w (sine_smooth c k z))).congr_of_eventuallyEq ?_
  have d : ContinuousAt e w := e.continuousAt k
  have l : ContinuousAt (a.map ∘ e) w := (a.map.continuousAt h).comp d
  have b : (a.map ∘ e) w - z ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    change z-z ∈ _; rw [sub_self]; exact ⟨by linarith [Real.pi_pos],by positivity⟩
  filter_upwards [d.eventually (a.map.open_source.mem_nhds h),
    (l.sub continuousAt_const).eventually (isOpen_Ioo.mem_nhds b)] with u hu g
  change a.map (e u) = z + Real.arcsin (sine z (e u))
  change a.map (e u) - z ∈ Ioo (-(Real.pi/2)) (Real.pi/2) at g
  rw [sine_sub hu,Real.arcsin_sin g.1.le g.2.le]
  ring

end Arc

end Ricci5.ProductAtlas
