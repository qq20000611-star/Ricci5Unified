import Ricci5.PeriodMatrixInverse
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The local hyperkähler test matrix in an oriented quaternionic orthonormal frame. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Quaternion Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.QuaternionFrame

/-- Four columns of a real endomorphism, with the Hilbert–Schmidt inner product. -/
abbrev Columns := PiLp 2 (fun _ : Fin 4 => ℍ)

/-- The ordered real quaternion basis 1,i,j,k. -/
def frame : Fin 4 → ℍ :=
  ![1, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

theorem frame_inner (i j : Fin 4) :
    ⟪frame i, frame j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> norm_num [frame, Quaternion.inner_def, Quaternion.re_mul]

theorem frame_norm_sq (i : Fin 4) : ‖frame i‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, frame_inner, if_pos rfl]

private theorem inner_mul_right (a b u : ℍ) :
    ⟪a*u, b*u⟫_ℝ = ‖u‖^2*⟪a,b⟫_ℝ := by
  have h := norm_add_sq_real (a*u) (b*u)
  rw [← add_mul, norm_mul, norm_mul, norm_mul] at h
  nlinarith only [h, congrArg (fun v : ℝ => v*‖u‖^2) (norm_add_sq_real a b)]

/-- The columns of left multiplication by i,j,k composed with right multiplication by a.
For an imaginary a these are the three symmetric tensors in the hyperkähler identification. -/
def mode (j : Fin 3) (a : ℍ) : Columns :=
  WithLp.toLp 2 (fun r => frame j.succ * (frame r * a))

theorem mode_inner (i j : Fin 3) (a : ℍ) :
    ⟪mode i a, mode j a⟫_ℝ = if i=j then 4*‖a‖^2 else 0 := by
  rw [PiLp.inner_apply]
  change (∑ r : Fin 4, ⟪frame i.succ * (frame r*a), frame j.succ * (frame r*a)⟫_ℝ) = _
  simp_rw [inner_mul_right, norm_mul, mul_pow, frame_norm_sq, one_mul, frame_inner, Fin.succ_inj]
  by_cases h : i=j <;> simp [h]

/-- Moving between frames or absorbing a scalar density preserves linearity in the mode. -/
theorem mode_smul (j : Fin 3) (s : ℝ) (a : ℍ) : mode j (s • a) = s • mode j a := by
  ext r : 1
  change frame j.succ * (frame r * (s • a)) = s • (frame j.succ * (frame r * a))
  rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm]

/-- Right multiplication by k in the quaternion basis represents e⁰∧e³ − e¹∧e². -/
theorem right_k_entry (i j : Fin 4) : ⟪frame i * frame 3, frame j⟫_ℝ =
    (if i=0 ∧ j=3 then 1 else 0) - (if i=3 ∧ j=0 then 1 else 0) -
    (if i=1 ∧ j=2 then 1 else 0) + (if i=2 ∧ j=1 then 1 else 0) := by
  rw [show frame 3 = (⟨0,0,0,1⟩ : ℍ) by rfl]
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [frame, Quaternion.inner_def, Quaternion.re_mul]

/-- The columns define symmetric trace-free real tensors whenever a is imaginary. -/
theorem mode_symmetric_tracefree (j : Fin 3) (a : ℍ) (ha : a.re = 0) :
    (∀ i k, ⟪mode j a i, frame k⟫_ℝ = ⟪mode j a k, frame i⟫_ℝ) ∧
    ∑ i, ⟪mode j a i, frame i⟫_ℝ = 0 := by
  obtain ⟨w,x,y,z⟩ := a
  change w=0 at ha
  subst w
  constructor
  · intro i k
    fin_cases j <;> fin_cases i <;> fin_cases k <;>
      simp [mode, frame, Quaternion.inner_def, Quaternion.re_mul]
  · fin_cases j <;> simp [Fin.sum_univ_four, mode, frame, Quaternion.inner_def, Quaternion.re_mul]

variable {S : Type*} [MeasurableSpace S]

/-- Integral of the pointwise test/multiplier pairing with independent scalar cutoffs. -/
def cutoffMatrix (μ : Measure S) (a : S → ℍ) (test mult : S → ℝ) : PeriodMatrix :=
  Matrix.of (fun i j => ∫ x, ⟪test x • mode i (a x), mult x • mode j (a x)⟫_ℝ ∂μ)

def coreMass (μ : Measure S) (a : S → ℍ) (test mult : S → ℝ) : ℝ :=
  4 * ∫ x, test x * mult x * ‖a x‖^2 ∂μ

theorem cutoffMatrix_eq (μ : Measure S) (a : S → ℍ) (test mult : S → ℝ) :
    cutoffMatrix μ a test mult = coreMass μ a test mult • (1 : PeriodMatrix) := by
  ext i j
  by_cases h : i=j
  · subst j
    change (∫ x, ⟪test x • mode i (a x), mult x • mode i (a x)⟫_ℝ ∂μ) = _
    simp only [real_inner_smul_left, real_inner_smul_right, mode_inner]
    rw [coreMass, ← integral_const_mul]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply integral_congr_ae
    exact .of_forall (fun x => by simp; ring)
  · simp [cutoffMatrix, h, real_inner_smul_left, real_inner_smul_right,
      mode_inner]

/-- A finite core on which the weighted energy density is bounded below certifies
a quantitative positive mass, uniformly if these data are uniform. -/
theorem coreMass_lower (μ : Measure S) (a : S → ℍ) (test mult : S → ℝ)
    {K : Set S} (hK : MeasurableSet K) (hfin : μ K ≠ ⊤) (d : ℝ)
    (hint : Integrable (fun x => test x * mult x * ‖a x‖^2) μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ test x * mult x * ‖a x‖^2)
    (hlo : ∀ x ∈ K, d ≤ test x * mult x * ‖a x‖^2) :
    4*(d*μ.real K) ≤ coreMass μ a test mult := by
  unfold coreMass
  gcongr
  rw [mul_comm d]
  exact (setIntegral_ge_of_const_le hK hfin hlo hint.integrableOn).trans
    (setIntegral_le_integral hint hpos)

/-- A reference core with positive retained mass controls an actual, possibly
nonsymmetric matrix. No invertibility or positivity of the actual matrix is assumed. -/
theorem inverse_from_core (μ : Measure S) (a : S → ℍ) (test mult : S → ℝ)
    (A : PeriodMatrix) {d : ℝ} (hd : 0 < d) (hm : d ≤ coreMass μ a test mult)
    (herr : ‖cutoffMatrix μ a test mult - A‖ ≤ d/2) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ 2/d := by
  rw [cutoffMatrix_eq] at herr
  exact inverse_near_scalar A hd hm herr

/-- Identify L² representatives with the two cutoff families in a material frame. -/
theorem pairingMatrix_of_cutoffs (μ : Measure S) (a : S → ℍ) (test mult : S → ℝ)
    (q m : Fin 3 → Lp Columns 2 μ)
    (hq : ∀ i, (⇑(q i)) =ᵐ[μ] fun x => test x • mode i (a x))
    (hm : ∀ j, (⇑(m j)) =ᵐ[μ] fun x => mult x • mode j (a x)) :
    pairingMatrix q m = cutoffMatrix μ a test mult := by
  ext i j
  change ⟪q i, m j⟫_ℝ = ∫ x, ⟪test x • mode i (a x), mult x • mode j (a x)⟫_ℝ ∂μ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq i, hm j] with x hx hy
  rw [hx, hy]

end Ricci5.PeriodMoments.QuaternionFrame
