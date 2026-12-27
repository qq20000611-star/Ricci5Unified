import Ricci5.KummerSiteTransition
import Ricci5.KummerEnergySeparated

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A uniform germ for all test one-forms. This order of quantifiers
permits comparison with another metric at each nearby point, with
a single fixed change of coordinates for the whole parameter path. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open Schauder.SecondOrder.Change

set_option maxHeartbeats 1000000 in
theorem site_pair_transition {Q : BackgroundScale} {g h : R → Mat} {u v : OneForm → R → R} {x y : R}
    (s : RoughSite Q g u x) (t : RoughSite Q h v y)
    (p : s.index.domain) (q : t.index.domain) (hp : s.param x = p.val)
    (hq : t.param y = q.val) (eq : t.index.param q = s.index.param p) :
    ∃ F : E → E, F x = y ∧ ContDiffAt ℝ 3 F x ∧
      ∀ᶠ z in 𝓝 x, ∀ f w, u f z ⬝ᵥ w = v f (F z) ⬝ᵥ fderiv ℝ F z w := by
  obtain ⟨F,hit,sm,law⟩ := site_map s t p q hp hq eq
  have ct : Tendsto F (𝓝 x) (𝓝 y) := hit ▸ sm.continuousAt
  let _ : Nonempty s.index.domain := ⟨p⟩
  let _ : Nonempty t.index.domain := ⟨q⟩
  refine ⟨F,hit,sm,?_⟩
  filter_upwards [s.data,ct.eventually t.data,s.smooth,ct.eventually t.smooth,
    sm.eventually (by norm_num),eventually_eventually_nhds.mpr law] with z ds dt cs cT dF around
  obtain ⟨a,ha,_,ua⟩ := ds
  obtain ⟨b,hb,_,ub⟩ := dt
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
  intro f w
  have l := ua f (coord.symm w)
  have r := ub f (coord.symm (fderiv ℝ F z w))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at l r
  exact l.trans ((pair (fun m Y => (f m Y).re) w).trans r.symm)

theorem site_metric_of_pairs {Q : BackgroundScale} {g h : R → Mat} {u v : OneForm → R → R}
    {x : R} {F : E → E} (s : RoughSite Q g u x) (t : RoughSite Q h v (F x))
    (dF : DifferentiableAt ℝ F x)
    (pair : ∀ f w, u f x ⬝ᵥ w = v f (F x) ⬝ᵥ fderiv ℝ F x w) :
    g x = (jac F x)ᵀ * h (F x) * jac F x := by
  obtain ⟨a,_,ga,ua⟩ := s.data.self_of_nhds
  obtain ⟨b,_,gb,ub⟩ := t.data.self_of_nhds
  apply metric_of_energy ga.positive gb.positive dF
  intro w
  have l := ga.energy (coord.symm w)
  have r := gb.energy (coord.symm (fderiv ℝ F x w))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at l r
  rw [l,r]
  apply energy_separated Q
  intro f
  have p := ua f (coord.symm w)
  have q := ub f (coord.symm (fderiv ℝ F x w))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at p q
  exact p.symm.trans ((pair f w).trans q)

end Ricci5.Kummer.RealGeometry
