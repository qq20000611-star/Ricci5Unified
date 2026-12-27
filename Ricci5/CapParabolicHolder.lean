import Ricci5.ProjectedForcing
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Data.Real.Sqrt

/-! Hölder control in the axial space-time metric and on each frozen a-scale box. -/
noncomputable section
open Set
open scoped InnerProductSpace Matrix.Norms.Operator NNReal ENNReal
namespace Ricci5.PeriodMoments

structure AxialPoint where
  z : ℝ
  t : ℝ

instance : MetricSpace AxialPoint where
  dist x y := |x.z-y.z| + Real.sqrt |x.t-y.t|
  dist_self x := by simp
  dist_comm x y := by rw [abs_sub_comm x.z y.z, abs_sub_comm x.t y.t]
  dist_triangle x y z := by
    have htime : Real.sqrt |x.t-z.t| ≤ Real.sqrt |x.t-y.t|+Real.sqrt |y.t-z.t| := by
      apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
      nlinarith only [abs_sub_le x.t y.t z.t,Real.sq_sqrt (abs_nonneg (x.t-y.t)),
        Real.sq_sqrt (abs_nonneg (y.t-z.t)),
        mul_nonneg (Real.sqrt_nonneg |x.t-y.t|) (Real.sqrt_nonneg |y.t-z.t|)]
    linarith only [htime,abs_sub_le x.z y.z z.z]
  eq_of_dist_eq_zero := by
    rintro ⟨z,t⟩ ⟨w,s⟩ h
    change |z-w|+Real.sqrt |t-s|=0 at h
    obtain ⟨hz,ht⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).1 h
    have ht' := (Real.sqrt_eq_zero (abs_nonneg _)).mp ht
    cases sub_eq_zero.mp (abs_eq_zero.mp hz)
    cases sub_eq_zero.mp (abs_eq_zero.mp ht')
    rfl

def AxialPoint.rescale (a : ℝ) (p : AxialPoint) : AxialPoint := ⟨p.z/a,p.t/a^2⟩

theorem AxialPoint.rescale_dist {a : ℝ} (ha : 0<a) (p q : AxialPoint) :
    dist (p.rescale a) (q.rescale a) = dist p q/a := by
  change |p.z/a-q.z/a|+Real.sqrt |p.t/a^2-q.t/a^2| = (|p.z-q.z|+Real.sqrt |p.t-q.t|)/a
  rw [← sub_div,← sub_div,abs_div,abs_div,abs_of_pos ha,abs_of_pos (sq_pos_of_pos ha),
    Real.sqrt_div (abs_nonneg _), Real.sqrt_sq ha.le, add_div]

private theorem holder_of_dist {P Y : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : P → Y} {s : Set P}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C*(dist x y)^(α:ℝ)) : HolderOnWith C α f s := by
  intro x hx y hy
  simpa only [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] using ENNReal.ofReal_le_ofReal (h x hx y hy)

variable {P H : Type*} [PseudoMetricSpace P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem pairing_holder {S : Set P} (q m : P → Fin 3 → H) {α Q M Lq Lm : ℝ≥0}
    (hq : ∀ i, HolderOnWith Lq α (fun x => q x i) S)
    (hm : ∀ i, HolderOnWith Lm α (fun x => m x i) S)
    (bq : ∀ x ∈ S, ∀ i, ‖q x i‖ ≤ Q) (bm : ∀ x ∈ S, ∀ i, ‖m x i‖ ≤ M) :
    HolderOnWith (3*(Lq*M+Q*Lm)) α (fun x => pairingMatrix (q x) (m x)) S := by
  apply holder_of_dist
  intro x hx y hy
  let d := (dist x y)^(α:ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  have localBound (i j : Fin 3) :
      ‖q x i-q y i‖*‖m x j‖ + ‖q y i‖*‖m x j-m y j‖ ≤ ((Lq:ℝ)*M+Q*Lm)*d := calc
    _ ≤ ((Lq:ℝ)*d)*M + Q*((Lm:ℝ)*d) := by
      have h1 := (hq i).dist_le hx hy
      have h2 := (hm j).dist_le hx hy
      rw [dist_eq_norm] at h1 h2
      exact add_le_add (mul_le_mul h1 (bm x hx j) (norm_nonneg _) (by positivity))
        (mul_le_mul (bq y hy i) h2 (norm_nonneg _) Q.coe_nonneg)
    _ = _ := by ring
  rw [dist_eq_norm]
  push_cast
  calc
    _ ≤ 3*(((Lq:ℝ)*M+Q*Lm)*d) :=
      pairing_norm_difference _ _ _ _ (by positivity) localBound
    _ = _ := by ring

theorem inverse_holder {S : Set P} (A : P → PeriodMatrix) {α K L : ℝ≥0}
    (hA : HolderOnWith L α A S) (hd : ∀ x ∈ S, (A x).det ≠ 0)
    (hb : ∀ x ∈ S, ‖(A x)⁻¹‖ ≤ K) : HolderOnWith (K^2*L) α (fun x => (A x)⁻¹) S := by
  apply holder_of_dist
  intro x hx y hy
  rw [dist_eq_norm]
  push_cast
  have hxy := hA.dist_le hx hy
  rw [dist_eq_norm] at hxy
  calc
    _ ≤ ‖(A x)⁻¹‖*‖A x-A y‖*‖(A y)⁻¹‖ := inverse_difference (hd x hx) (hd y hy)
    _ ≤ (K:ℝ)*(L*(dist x y)^(α:ℝ))*K :=
      mul_le_mul (mul_le_mul (hb x hx) hxy (norm_nonneg _) K.coe_nonneg)
        (hb y hy) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem multipliers_holder {S : Set P} (A : P → PeriodMatrix) (b : P → Coeff) {α K LA Lb B : ℝ≥0}
    (hA : HolderOnWith LA α A S) (hb : HolderOnWith Lb α b S)
    (hd : ∀ x ∈ S, (A x).det ≠ 0) (hK : ∀ x ∈ S, ‖(A x)⁻¹‖ ≤ K)
    (hB : ∀ x ∈ S, ‖b x‖ ≤ B) :
    HolderOnWith (K*Lb+K^2*LA*B) α (fun x => multipliers (A x) (b x)) S := by
  apply holder_of_dist
  intro x hx y hy
  rw [dist_eq_norm]
  push_cast
  have h1 := hA.dist_le hx hy
  have h2 := hb.dist_le hx hy
  rw [dist_eq_norm] at h1 h2
  calc
    _ ≤ (K:ℝ)*‖b x-b y‖+(K:ℝ)^2*‖A x-A y‖*‖b y‖ :=
      multipliers_difference (hd x hx) (hd y hy) (hK x hx) (hK y hy) _ _
    _ ≤ (K:ℝ)*(Lb*(dist x y)^(α:ℝ)) + (K:ℝ)^2*(LA*(dist x y)^(α:ℝ))*B :=
      add_le_add (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
        (mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (hB y hy) (norm_nonneg _) (by positivity))
    _ = _ := by ring
end Ricci5.PeriodMoments
