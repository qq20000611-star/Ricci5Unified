import Ricci5.KummerSiteMap
import Ricci5.KummerSiteTangent
import Ricci5.KummerSitePolarization
import Ricci5.KummerPatchGrad

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real pullback laws for two genuine RoughSites through the same point.
No smoothness of the one-form itself is required in the reading identity. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change

set_option maxHeartbeats 1000000 in
theorem site_transition {Q : BackgroundScale} {g h : R → Mat} {u v : OneForm → R → R} {x y : R}
    (s : RoughSite Q g u x) (t : RoughSite Q h v y)
    (p : s.index.domain) (q : t.index.domain) (hp : s.param x = p.val)
    (hq : t.param y = q.val) (eq : t.index.param q = s.index.param p) :
    ∃ F : E → E, F x = y ∧ ContDiffAt ℝ 3 F x ∧
      (∀ᶠ z in 𝓝 x, g z = (jac F z)ᵀ * h (F z) * jac F z) ∧
      ∀ f : OneForm, u f =ᶠ[𝓝 x] pullForm F (v f) := by
  obtain ⟨F,hit,sm,law⟩ := site_map s t p q hp hq eq
  have ct : Tendsto F (𝓝 x) (𝓝 y) := hit ▸ sm.continuousAt
  let _ : Nonempty s.index.domain := ⟨p⟩
  let _ : Nonempty t.index.domain := ⟨q⟩
  have both : ∀ᶠ z in 𝓝 x,
      g z = (jac F z)ᵀ * h (F z) * jac F z ∧ ∀ f : OneForm, u f z = pullForm F (v f) z := by
    filter_upwards [s.data,ct.eventually t.data,s.smooth,ct.eventually t.smooth,
      sm.eventually (by norm_num),eventually_eventually_nhds.mpr law] with z ds dt cs cT dF around
    obtain ⟨a,ha,ga,ua⟩ := ds
    obtain ⟨b,hb,gb,ub⟩ := dt
    have hsite := around.self_of_nhds
    have meet : t.index.param b = s.index.param a := by
      have inside : s.index.chart.symm (s.param z) ∈ t.index.chart.source := hsite.2
      have shift : t.index.chart (s.index.chart.symm (s.param z)) = b.val :=
        hsite.1.symm.trans hb
      have j := t.index.chart.left_inv inside
      rw [shift,ha,s.index.chart_symm_param a,t.index.chart_symm_param b] at j
      exact j
    have df := dF.differentiableAt (by norm_num)
    have pair := site_tangent a b meet ha (cs.differentiableAt (by simp))
      (cT.differentiableAt (by simp)) df (around.mono fun _ w => w.1)
    constructor
    · apply metric_of_energy ga.positive gb.positive df
      intro w
      have l := ga.energy (coord.symm w)
      have r := gb.energy (coord.symm (fderiv ℝ F z w))
      simp only [ContinuousLinearEquiv.apply_symm_apply] at l r
      exact l.trans ((pair Q.energy w).trans r.symm)
    · intro f
      apply form_of_pair df
      intro w
      have l := ua f (coord.symm w)
      have r := ub f (coord.symm (fderiv ℝ F z w))
      simp only [ContinuousLinearEquiv.apply_symm_apply] at l r
      exact l.trans ((pair (fun m Y => (f m Y).re) w).trans r.symm)
  exact ⟨F,hit,sm,both.mono fun _ h => h.1,fun f => both.mono fun _ h => h.2 f⟩

end Ricci5.Kummer.RealGeometry
