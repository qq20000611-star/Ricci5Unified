import Ricci5.EguchiHansonChart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! The radial coordinate ranges from b to 2b; both azimuthal angles have
period 2π on the lens-space link. Endpoints have zero coordinate volume. -/

noncomputable section
open Set Filter MeasureTheory Matrix
namespace Ricci5.EguchiHanson

private def lower (b : ℝ) : Fin 4 → ℝ := ![b, 0, 0, 0]
private def upper (b : ℝ) : Fin 4 → ℝ := ![2*b, Real.pi, 2*Real.pi, 2*Real.pi]

def shellBox (b : ℝ) : Set Space4 := univ.pi fun i => Ioc (lower b i) (upper b i)

def shellMeasure (b : ℝ) : Measure Space4 := volume.restrict (shellBox b)

private theorem shellBox_measurable (b : ℝ) : MeasurableSet (shellBox b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem shellMeasure_radius (b : ℝ) : ∀ᵐ x ∂(shellMeasure b), b < x 0 :=
  (ae_restrict_mem (μ := (volume : Measure Space4)) (shellBox_measurable b)).mono
    fun _ hx => (hx 0 (mem_univ _)).1

private theorem shellMeasure_pi (b : ℝ) :
    shellMeasure b = Measure.pi (fun i => (volume : Measure ℝ).restrict (Ioc (lower b i) (upper b i))) :=
  Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) _

private def densityFactor : Fin 4 → ℝ → ℝ := ![fun r => r^3/8, Real.sin, fun _ => 1, fun _ => 1]

private theorem density_ae {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun x => Real.sqrt (metric a x).det) =ᵐ[shellMeasure b]
      fun x => ∏ i, densityFactor i (x i) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Space4)) (shellBox_measurable b)] with x hx
  have hr : b < x 0 := (hx 0 (mem_univ _)).1
  have hθ : x 1 ∈ Ioc 0 Real.pi := hx 1 (mem_univ _)
  rw [volume_density ha x (hab.trans_lt hr) ⟨hθ.1.le, hθ.2⟩, Fin.prod_univ_four]
  simp [densityFactor]
  ring

theorem model_density_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun x => Real.sqrt (metric a x).det) (shellMeasure b) := by
  apply Integrable.congr _ (density_ae ha hab).symm
  rw [shellMeasure_pi]
  apply Integrable.fintype_prod
  intro i
  have hc : Continuous (densityFactor i) := by fin_cases i <;> simp [densityFactor] <;> fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem shell_volume {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x, Real.sqrt (metric a x).det ∂(shellMeasure b)) = 15 * Real.pi^2 / 4 * b^4 := by
  rw [integral_congr_ae (density_ae ha hab), shellMeasure_pi,
    integral_fintype_prod_eq_prod, Fin.prod_univ_four]
  have hb : b ≤ 2*b := by linarith
  have hπ : 0 ≤ 2*Real.pi := by positivity
  change (∫ r in Ioc b (2*b), r^3/8) * (∫ θ in Ioc 0 Real.pi, Real.sin θ) *
    (∫ _ in Ioc 0 (2*Real.pi), (1:ℝ)) * (∫ _ in Ioc 0 (2*Real.pi), (1:ℝ)) = _
  rw [← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_of_le hπ, intervalIntegral.integral_div, integral_pow, integral_sin]
  simp
  ring

/-- The Gram matrix of this coframe equals the coordinate metric. -/
def orthonormalCoframe (a : ℝ) (x : Space4) : Mat4 :=
  diagonal (fun i => Real.sqrt (weights a x i)) * transvection (3:Fin 4) 2 (Real.cos (x 1))

theorem coframe_gram {a : ℝ} (ha : 0 < a) (x : Space4) (hr : a < x 0) :
    (orthonormalCoframe a x)ᵀ * orthonormalCoframe a x = metric a x := by
  have hw (i : Fin 4) : 0 ≤ weights a x i := by
    have hF := (profile_pos ha hr).le
    fin_cases i <;> simp [weights, angular] <;> positivity
  have hs : (transvection (3:Fin 4) 2 (Real.cos (x 1)))ᴴ =
      (transvection (3:Fin 4) 2 (Real.cos (x 1)))ᵀ := by ext; simp
  dsimp only [orthonormalCoframe, metric]
  rw [hs, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp_rw [← sq, Real.sq_sqrt (hw _)]
  rw [Matrix.mul_assoc]

/-- Component bounds in the reference orthonormal coframe control the
Jacobian of a perturbed metric without assuming a shell volume bound. -/
theorem frame_density_bound (w A : Mat4) {D : ℝ} (h : ∀ i j, |A i j| ≤ D) :
    Real.sqrt (wᵀ*A*w).det ≤ Real.sqrt (24*D^4) * Real.sqrt (wᵀ*w).det := by
  have hd : |A.det| ≤ 24*D^4 := by
    simpa [Fintype.card_fin, Nat.factorial, nsmul_eq_mul] using
      (Matrix.det_le (abv := AbsoluteValue.abs) h)
  have hdet := (le_abs_self A.det).trans hd
  simp only [det_mul, det_transpose]
  rw [show w.det*A.det*w.det = (w.det*w.det)*A.det by ring,
    Real.sqrt_mul (mul_self_nonneg _)]
  exact mul_comm (Real.sqrt (w.det * w.det)) (Real.sqrt A.det) ▸
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdet) (Real.sqrt_nonneg _)

/-- Coordinate mass of a possibly truncated shell. The actual metric
components A are expressed in the model coframe. -/
def chartDensity (a : ℝ) (A : Space4 → Mat4) (x : Space4) : ℝ :=
  let w := orthonormalCoframe a x
  Real.sqrt (wᵀ*A x*w).det

theorem perturbed_shell_volume_le {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (U : Set Space4) (A : Space4 → Mat4)
    (hA : ∀ᵐ x ∂(shellMeasure b), x ∈ U → ∀ i j, |A x i j| ≤ D)
    (hμ : AEStronglyMeasurable (U.indicator (chartDensity a A)) (shellMeasure b)) :
    (∫ x, U.indicator (chartDensity a A) x ∂(shellMeasure b)) ≤
      (Real.sqrt (24*D^4) * (15 * Real.pi^2/4))*b^4 := by
  have hbnd : ∀ᵐ x ∂(shellMeasure b), U.indicator (chartDensity a A) x ≤
      Real.sqrt (24*D^4) * Real.sqrt (metric a x).det := by
    filter_upwards [hA, ae_restrict_mem (μ := (volume : Measure Space4)) (shellBox_measurable b)]
      with x hx hbox
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu, chartDensity]
      have hr : b < x 0 := (hbox 0 (mem_univ _)).1
      simpa only [coframe_gram ha x (hab.trans_lt hr)] using
        frame_density_bound (orthonormalCoframe a x) (A x) (hx hu)
    · rw [indicator_of_notMem hu]
      positivity
  have href := (model_density_integrable ha hab).const_mul (Real.sqrt (24*D^4))
  have hnon (x : Space4) : 0 ≤ U.indicator (chartDensity a A) x :=
    indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  have hI := href.mono' hμ (hbnd.mono fun x hx => by simpa [Real.norm_of_nonneg (hnon x)] using hx)
  calc
    _ ≤ _ := integral_mono_ae hI href hbnd
    _ = _ := by rw [integral_const_mul, shell_volume ha hab]; ring

end Ricci5.EguchiHanson
