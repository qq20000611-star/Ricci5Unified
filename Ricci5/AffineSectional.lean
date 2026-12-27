import Ricci5.SliceAlgebra
import Ricci5.MetricScaling

/-! Translation and independent constant scalings of the coordinate axes
preserve the sectional curvature of each coordinate plane. -/

noncomputable section
open Filter Topology Matrix
namespace Ricci5.LocalMetric
variable {d : ℕ}

def axisMap (b s x : CoordinateSpace d) : CoordinateSpace d := fun i => b i+s i*x i
def scaleMatrix (s : CoordinateSpace d) (G : CoordinateMatrix d) : CoordinateMatrix d :=
  fun i j => s i*s j*G i j
def axisPull (b s : CoordinateSpace d) (g : CoordinateSpace d → CoordinateMatrix d)
    (x : CoordinateSpace d) : CoordinateMatrix d := scaleMatrix s (g (axisMap b s x))

theorem axisMap_smooth (b s : CoordinateSpace d) : ContDiff ℝ 2 (axisMap b s) := by
  apply contDiff_pi.mpr
  intro i
  unfold axisMap
  fun_prop

theorem partial_axis {f : CoordinateSpace d → ℝ} {b s x : CoordinateSpace d}
    (hf : DifferentiableAt ℝ f (axisMap b s x)) (i : Fin d) :
    partialDeriv (fun y => f (axisMap b s y)) i x = s i*partialDeriv f i (axisMap b s x) := by
  let A : CoordinateSpace d →L[ℝ] CoordinateSpace d :=
    ContinuousLinearMap.pi (fun k => s k • ContinuousLinearMap.proj k)
  have hA : HasFDerivAt (axisMap b s) A x := by
    apply hasFDerivAt_pi.mpr
    intro k
    exact ((hasFDerivAt_apply (𝕜 := ℝ) k x).const_smul (s k)).const_add (b k)
  have he : A (Pi.single i 1) = s i • (Pi.single i 1 : CoordinateSpace d) := by
    ext k
    by_cases hh : k=i <;> simp [A, hh, smul_eq_mul]
  change fderiv ℝ (f ∘ axisMap b s) x _ = _
  rw [(hf.hasFDerivAt.comp x hA).fderiv, ContinuousLinearMap.comp_apply, he, map_smul]
  rfl

private theorem mat_diag (s : CoordinateSpace d) (G : CoordinateMatrix d) :
    scaleMatrix s G = diagonal s * G * diagonal s := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold scaleMatrix
  ring

private theorem inv_scaleMatrix {s : CoordinateSpace d} (hs : ∀ k, s k ≠ 0) (G : CoordinateMatrix d)
    (i j : Fin d) : (scaleMatrix s G)⁻¹ i j = (s i)⁻¹*(s j)⁻¹*G⁻¹ i j := by
  have hinv : (diagonal s)⁻¹ = diagonal (fun k => (s k)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp [hs]
  rw [mat_diag, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem RegularAt.axisPull {b s x : CoordinateSpace d} {g : CoordinateSpace d → CoordinateMatrix d}
    (h : RegularAt g (axisMap b s x)) (hs : ∀ k, s k ≠ 0) : RegularAt (axisPull b s g) x := by
  constructor
  · filter_upwards [(axisMap_smooth b s).continuous.continuousAt.eventually h.positive] with y hy
    rw [LocalMetric.axisPull, mat_diag]
    have ht : (diagonal s)ᴴ = diagonal s := by
      ext i j
      by_cases he : i = j
      · subst j
        simp
      · simp [he, Ne.symm he]
    have hinj : Function.Injective ((diagonal s).mulVec) := by
      intro u v huv
      funext i
      have hi := congrFun huv i
      simpa [Matrix.mulVec_diagonal, hs] using hi
    simpa only [ht] using hy.conjTranspose_mul_mul_same hinj
  · intro i j
    exact ((h.smooth i j).comp x (axisMap_smooth b s).contDiffAt).const_smul (s i*s j)

private theorem firstKind_pull {b s x : CoordinateSpace d} {g : CoordinateSpace d → CoordinateMatrix d}
    (h : RegularAt g (axisMap b s x)) (p i j : Fin d) :
    firstKind (axisPull b s g) x p i j = (s p*(s i*s j))*firstKind g (axisMap b s x) p i j := by
  have hd (k l : Fin d) := (h.smooth k l).differentiableAt (by norm_num)
  simp only [firstKind, axisPull, scaleMatrix, partial_scale, partial_axis (hd _ _)]
  ring

private theorem firstKind_pull_deriv {b s x : CoordinateSpace d} {g : CoordinateSpace d → CoordinateMatrix d}
    (h : RegularAt g (axisMap b s x)) (m p i j : Fin d) :
    partialDeriv (fun y => firstKind (axisPull b s g) y p i j) m x =
      (s p*(s i*s j))*(s m*partialDeriv (fun y => firstKind g y p i j) m (axisMap b s x)) := by
  have he := ((axisMap_smooth b s).continuous.continuousAt.eventually h.near).mono
    fun _ hy => firstKind_pull hy p i j
  rw [partial_germ_eq he, partial_scale, partial_axis (firstKind_diff h p i j)]

private theorem dual_scaled {s : CoordinateSpace d} (hs : ∀ k, s k ≠ 0) (G : CoordinateMatrix d)
    (a c : ℝ) (u v : CoordinateSpace d) :
    dualPair (scaleMatrix s G) (fun l => (s l*a)*u l) (fun l => (s l*c)*v l) = a*c*dualPair G u v := by
  simp only [dualPair, Matrix.mulVec, dotProduct, inv_scaleMatrix hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  field_simp [hs]

theorem lowered_axisPull {b s x : CoordinateSpace d} {g : CoordinateSpace d → CoordinateMatrix d}
    (h : RegularAt g (axisMap b s x)) (hs : ∀ k, s k ≠ 0) (p k i j : Fin d) :
    lowered (axisPull b s g) x p k i j = (s p*s k*s i*s j) * lowered g (axisMap b s x) p k i j := by
  rw [lowered_formula (h.axisPull hs), lowered_formula h, firstKind_pull_deriv h, firstKind_pull_deriv h]
  simp only [firstKind_pull h, axisPull, dual_scaled hs]
  ring

theorem sectional_axisPull {b s x : CoordinateSpace d} {g : CoordinateSpace d → CoordinateMatrix d}
    (h : RegularAt g (axisMap b s x)) (hs : ∀ k, s k ≠ 0) (i j : Fin d) :
    coordinateSectional (axisPull b s g) x i j = coordinateSectional g (axisMap b s x) i j := by
  change lowered (axisPull b s g) x i j i j / planeGram (axisPull b s g x) i j =
    lowered g (axisMap b s x) i j i j / planeGram (g (axisMap b s x)) i j
  rw [lowered_axisPull h hs]
  have hd : planeGram (axisPull b s g x) i j = (s i*s j*s i*s j)*planeGram (g (axisMap b s x)) i j := by
    unfold planeGram axisPull scaleMatrix
    ring
  rw [hd, mul_div_mul_left _ _ (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hs i) (hs j)) (hs i)) (hs j))]

end Ricci5.LocalMetric
