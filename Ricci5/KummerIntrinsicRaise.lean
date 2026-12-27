import Ricci5.KummerIntrinsicLow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Reconstructing a higher continuous derivative from its partials -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem inverse_entries {d : ℕ} {n : WithTop ℕ∞} {A : X → CoordinateMatrix d} {z : X}
    (h : ∀ i j, ContDiffAt ℝ n (fun w => A w i j) z) (det : (A z).det ≠ 0) (i j : Fin d) :
    ContDiffAt ℝ n (fun w => (A w)⁻¹ i j) z := by
  have smooth_det {B : X → CoordinateMatrix d}
      (hb : ∀ k l, ContDiffAt ℝ n (fun w => B w k l) z) :
      ContDiffAt ℝ n (fun w => (B w).det) z := by
    simp_rw [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun k _ => hb (σ k) k
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((smooth_det h).inv det).mul
  apply smooth_det
  intro k l
  by_cases eq : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne eq]
    exact h k l


theorem raise {d : ℕ} {n : ℕ} {p : CoordinateSpace d} {f : CoordinateSpace d → ℝ}
    (df : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y)
    (k : ∀ i, ContDiffAt ℝ n (partialDeriv f i) p) :
    ContDiffAt ℝ ((n:WithTop ℕ∞)+1) f p := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fderiv ℝ f,⟨_,df,fun _ m => m.hasFDerivAt⟩,?_⟩
  let e (i : Fin d) := (ContinuousLinearMap.proj i : CoordinateSpace d →L[ℝ] ℝ)
  have r : fderiv ℝ f = fun y => ∑ i, partialDeriv f i y • e i := by
    funext y
    ext v
    have hv : v = ∑ i, v i • (Pi.single i 1 : CoordinateSpace d) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul,partialDeriv, e, ContinuousLinearMap.proj_apply,mul_comm]
  rw [r]
  exact ContDiffAt.sum (fun i _ => (k i).smul contDiffAt_const)

theorem gamma_one (b : RegularAt h x) (l i j : Index5) :
    ContDiffAt ℝ 1 (fun y => christoffel h y l i j) x := by
  have v := inverse_entries b.smooth b.at_point.det_pos.ne'
  have d (p q k : Index5) := partial_contDiff (n:=2) (m:=1) (b.smooth p q) (by decide) k
  exact contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
    ((v l k).of_le (by norm_num)).mul (((d _ _ _).add (d _ _ _)).sub (d _ _ _)))

end Ricci5.Intrinsic
