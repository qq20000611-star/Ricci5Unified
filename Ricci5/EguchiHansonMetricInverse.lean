import Ricci5.EguchiHansonMetricGram

/-! Actual invertibility of the normalized geometric moment matrix.
The bound is independent of the bolt radius and of both cutoff radii. -/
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

open Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator

def Plateau (d : RadialCutoff a) : Prop := ∀ r∈Ioc (2*a) (3*a), d.val r=1

theorem mass_lower (ha : 0<a) {d e : RadialCutoff a} (p : Plateau d) (q : Plateau e) :
    shellMass ≤ radialModelMass a (fun r => d.val r*e.val r) := by
  apply radialModelMass_lower ha (d.measurable.mul e.measurable)
  · intro r h
    exact ⟨mul_nonneg (d.range r h).1 (e.range r h).1,
      (mul_le_of_le_one_right (d.range r h).1 (e.range r h).2).trans (d.range r h).2⟩
  · intro r h
    rw [Pi.mul_apply,p r h,q r h,one_mul]

theorem inverse_of_metric_error (ha : 0<a) {d e : RadialCutoff a} (p : Plateau d)
    (q : Plateau e) {A : PeriodMatrix}
    (err : ‖pairingMatrix (testLp ha d) (testLp ha e)-A‖≤shellMass/2) :
    A.det≠0 ∧ ‖A⁻¹‖≤2/shellMass := by
  rw [testLp_matrix] at err
  exact inverse_near_scalar A shellMass_pos (mass_lower ha p q) err

theorem testLp_inverse (ha : 0<a) {d e : RadialCutoff a} (p : Plateau d) (q : Plateau e) :
    (pairingMatrix (testLp ha d) (testLp ha e)).det≠0 ∧
    ‖(pairingMatrix (testLp ha d) (testLp ha e))⁻¹‖≤2/shellMass :=
  inverse_of_metric_error ha p q (by rw [sub_self,norm_zero]; exact half_pos shellMass_pos |>.le)

open Ricci5.Kummer.Radial
def innerTest (a R : ℝ) : RadialCutoff a where
  val r := cutoff (2*r/R)
  measurable := cutoff_smooth.continuous.measurable.comp (by fun_prop)
  range _ _ := ⟨cutoff_nonneg _,cutoff_le_one _⟩

theorem innerTest_plateau (ha : 0<a) {R : ℝ} (h : 6*a≤R) : Plateau (innerTest a R) := by
  intro r m
  exact cutoff_inner ((div_le_one (by linarith : 0<R)).mpr (by linarith [m.2]))

theorem test_pair_inverse (ha : 0<a) {R : ℝ} (h : 6*a≤R) :
    (pairingMatrix (testLp ha (innerTest a R)) (testLp ha (shellCutoff ha))).det≠0 ∧
    ‖(pairingMatrix (testLp ha (innerTest a R)) (testLp ha (shellCutoff ha)))⁻¹‖≤2/shellMass :=
  testLp_inverse ha (innerTest_plateau ha h) (fun _ m => shellCutoff_one ha ⟨m.1.le,m.2⟩)

theorem eventually_test_inverse {ι : Type*} {l : Filter ι} (ha : 0<a)
    {A : ι → PeriodMatrix} {d e : RadialCutoff a} (p : Plateau d) (q : Plateau e)
    (lim : Tendsto A l (𝓝 (pairingMatrix (testLp ha d) (testLp ha e)))) :
    ∀ᶠ i in l, (A i).det≠0 ∧ ‖(A i)⁻¹‖≤2/shellMass := by
  filter_upwards [Metric.tendsto_nhds.mp lim (shellMass/2) (half_pos shellMass_pos)] with i h
  rw [dist_eq_norm,norm_sub_rev] at h
  exact inverse_of_metric_error ha p q h.le

end Ricci5.EguchiHanson.Link
