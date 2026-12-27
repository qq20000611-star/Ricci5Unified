import Ricci5.EguchiHansonMetricShells

/-! Passing from radial power bounds and local convergence to the
material-moment condition for the metric measure. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

variable {σ Q W : ℝ} {f g : OpenChart → Columns}

theorem test_on_ring (ha : 0<a) (hq : 0≤Q) {n : ℕ} {x : OpenChart} (h : x∈ringSet a n) :
    Q/(distanceR a x)^4 ≤ (Q/a^4)/((2:ℝ)^n)^4 := by
  have p : 0<a*2^n := by positivity
  have v := div_le_div_of_nonneg_left hq (pow_pos p 4) (pow_le_pow_left₀ p.le h.1 4)
  rw [mul_pow] at v
  refine v.trans_eq ?_
  field_simp

theorem field_on_ring (ha : 0<a) (hw : 0≤W) (hs : 0<σ)
    {n : ℕ} {x : OpenChart} (h : x∈ringSet a n) :
    W*(distanceR a x)^(-σ)≤(W*a^(-σ))*ratio σ^n := by
  have p : 0<a*2^n := by positivity
  have m := Real.rpow_le_rpow_of_nonpos p h.1 (neg_nonpos.mpr hs.le)
  rw [Real.mul_rpow ha.le (by positivity)] at m
  rw [mul_assoc,ratio,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)),
    mul_comm (-σ),Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ))]
  exact mul_le_mul_of_nonneg_left m hw

theorem metric_shell_bounds (ha : 0<a) (hs : 0<σ) (hq : 0≤Q) (hw : 0≤W)
    (m : AEStronglyMeasurable (fun x => ⟪f x,g x⟫) (chartVol ha))
    (q : ∀ᵐ x ∂chartVol ha, ‖f x‖≤Q/(distanceR a x)^4)
    (w : ∀ᵐ x ∂chartVol ha, ‖g x‖≤W*(distanceR a x)^(-σ)) :
    ShellBounds (chartVol ha) (ringSet a) f g σ (Q/a^4) (W*a^(-σ)) (shellFactor a) where
  finite n := (lt_of_le_of_lt (ring_volume ha n) ENNReal.ofReal_lt_top).ne
  volume n := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ring_volume ha n)).trans_eq
      (ENNReal.toReal_ofReal (by unfold shellFactor; positivity))
  measurable _ := m.restrict
  test n := by
    filter_upwards [ae_restrict_of_ae q,ae_restrict_mem (measurable_ring a n)] with x u v
    exact u.trans (test_on_ring ha hq v)
  field n := by
    filter_upwards [ae_restrict_of_ae w,ae_restrict_mem (measurable_ring a n)] with x u v
    exact u.trans (field_on_ring ha hw hs v)

structure RadialMoments (ha : 0<a) (q w : OpenChart → Columns) where
  tests : ℕ → OpenChart → Columns
  fields : ℕ → OpenChart → Columns
  σ : ℝ
  Q : ℝ
  W : ℝ
  exponent : 0<σ
  test_nn : 0≤Q
  field_nn : 0≤W
  measurable : ∀ n, AEStronglyMeasurable (fun x => ⟪tests n x,fields n x⟫) (chartVol ha)
  test : ∀ n, ∀ᵐ x ∂chartVol ha, ‖tests n x‖≤Q/(distanceR a x)^4
  field : ∀ n, ∀ᵐ x ∂chartVol ha, ‖fields n x‖≤W*(distanceR a x)^(-σ)
  test_lim : ∀ᵐ x ∂chartVol ha, Tendsto (fun n => tests n x) atTop (𝓝 (q x))
  field_lim : ∀ᵐ x ∂chartVol ha, Tendsto (fun n => fields n x) atTop (𝓝 (w x))
  moment : ∀ n, ∫ x, ⟪tests n x,fields n x⟫ ∂chartVol ha=0

def RadialMoments.material (p : RadialMoments ha f g) : MaterialLimit (chartVol ha) f g where
  S := ringSet a
  measurable := measurable_ring a
  disjoint := rings_disjoint ha
  cover := rings_cover ha
  tests := p.tests
  fields := p.fields
  σ := p.σ
  Q := p.Q/a^4
  W := p.W*a^(-p.σ)
  V := shellFactor a
  decay := p.exponent
  test_bound := div_nonneg p.test_nn (by positivity)
  field_bound := mul_nonneg p.field_nn (by positivity)
  bounds n := metric_shell_bounds ha p.exponent p.test_nn p.field_nn
    (p.measurable n) (p.test n) (p.field n)
  test_limit _ := ae_restrict_of_ae p.test_lim
  field_limit _ := ae_restrict_of_ae p.field_lim
  constraint := p.moment

end Ricci5.EguchiHanson.Link
