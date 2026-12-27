import Ricci5.KummerRaisedResidual
import Ricci5.KummerScaledChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Lie correction in normalized charts. Passing through the
symmetric covariant derivative keeps the metric and the covector at
the same scale, even for nonlinear local changes. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open LocalMetric (RegularAt partial_scale)
open LocalMetric.OrthogonalSlice (lieMetric)
open LocalMetric.ShiftedSlice

variable {g h : MetricField} {F : E → E} {x : E} {u v : E → E}

def raisedLie (g : MetricField) (w : E → E) : MetricField := lieMetric g (raisedOne g w)

theorem raisedLie_eq (rg : RegularAt g x) (hu : ∀ i, ContDiffAt ℝ 2 (entries u i) x) :
    raisedLie g u x = gradOne g u x + (gradOne g u x)ᵀ := by
  have a := (lie_eq_near rg (raisedOne_c2 (w:=u) rg hu)).self_of_nhds
  have b : gradOne g (lowerField g (raisedOne g u)) x = gradOne g u x :=
    grad_congr (lower_raisedOne rg u)
  unfold raisedLie
  rw [a]
  ext i j
  simp only [symGrad, b, Matrix.add_apply, Matrix.transpose_apply]

theorem raisedLie_change (c : MetricChangeAt g h F x)
    (hu : ∀ i, ContDiffAt ℝ 2 (entries u i) x)
    (hv : ∀ i, ContDiffAt ℝ 2 (entries v i) (F x))
    (e : u =ᶠ[𝓝 x] pullForm F v) :
    raisedLie g u x = (jac F x)ᵀ * raisedLie h v (F x) * jac F x := by
  rw [raisedLie_eq c.source hu, raisedLie_eq c.target hv, grad_congr e,
    first c (fun i => (hv i).differentiableAt (by norm_num))]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]

theorem raisedLie_homothety {a : ℝ} (ha : 0 < a) (rg : RegularAt (fun y => a • g y) x)
    (hu : ∀ i, ContDiffAt ℝ 2 (entries u i) x) :
    raisedLie (fun y => a • g y) (a • u) x = a • raisedLie g u x := by
  have rg' : RegularAt g x := by
    simpa only [inv_smul_smul₀ ha.ne'] using! regular_smul rg (inv_pos.mpr ha)
  have hu' : ∀ i, ContDiffAt ℝ 2 (entries (a • u) i) x := fun i =>
    contDiffAt_const.mul (hu i)
  have de : gradOne g (a • u) x = a • gradOne g u x := by
    ext i j
    simp only [gradOne, connOne, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, partial_scale,
      mul_sub, Finset.mul_sum]
    simp only [mul_left_comm a]
  rw [raisedLie_eq rg hu', raisedLie_eq rg' hu, FibreScale.grad ha, de, Matrix.transpose_smul,
    smul_add]

theorem raisedLie_scaled_change {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : MetricChangeAt (fun y => a • g y) (fun y => b • h y) F x)
    (hu : ∀ i, ContDiffAt ℝ 2 (entries u i) x)
    (hv : ∀ i, ContDiffAt ℝ 2 (entries v i) (F x))
    (e : a • u =ᶠ[𝓝 x] pullForm F (b • v)) :
    a • raisedLie g u x = (jac F x)ᵀ * (b • raisedLie h v (F x)) * jac F x := by
  rw [← raisedLie_homothety ha c.source hu, ← raisedLie_homothety hb c.target hv]
  exact raisedLie_change c (fun i => contDiffAt_const.mul (hu i))
    (fun i => contDiffAt_const.mul (hv i)) e

end Ricci5.Kummer.Schauder.SecondOrder.Change
