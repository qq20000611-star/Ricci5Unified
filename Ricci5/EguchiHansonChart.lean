import Ricci5.EguchiHanson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Radial dilation is a coordinate pullback of the metric. The angular
coordinates do not scale. We also compute the Riemannian volume density
directly from the same metric matrix. -/

noncomputable section
open Filter Set Topology Matrix
namespace Ricci5.EguchiHanson

/-- Euler coframe with last row dψ + cos θ dφ. -/
def coframe (k i : Fin 4) (θ : ℝ) : ℝ :=
  transvection (3:Fin 4) 2 (Real.cos θ) k i

theorem entry (a : ℝ) (x : Space4) (i j : Fin 4) :
    metric a x i j = ∑ k, coframe k i (x 1) * weights a x k * coframe k j (x 1) := by
  unfold metric
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, coframe]

theorem metric_entry_smooth {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ chart a) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => metric a y i j) x := by
  have hr := (ha.trans hx.1).ne'
  have hF := (profile_pos ha hx.1).ne'
  have hprofile : ContDiffAt ℝ 2 (fun y : Space4 => profile a (y 0)) x := by
    unfold profile
    fun_prop (disch := positivity)
  have hw (k : Fin 4) : ContDiffAt ℝ 2 (fun y : Space4 => weights a y k) x := by
    fin_cases k <;> simp [weights, angular] <;> fun_prop (disch := assumption)
  have hs (k l : Fin 4) : ContDiffAt ℝ 2 (fun y : Space4 => coframe k l (y 1)) x := by
    simp only [coframe, transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
    split_ifs <;> fun_prop
  simp_rw [entry]
  exact ContDiffAt.sum fun k _ => ((hs k i).mul (hw k)).mul (hs k j)

/-- The derivative entries of (r,θ,φ,ψ) ↦ (a r,θ,φ,ψ). -/
def radialFactor (a : ℝ) (i : Fin 4) : ℝ := if i = 0 then a else 1

def dilateRadius (a : ℝ) (y : Space4) : Space4 := fun i => radialFactor a i * y i

theorem dilateRadius_partial (a : ℝ) (y : Space4) (i j : Fin 4) :
    LocalMetric.partialDeriv (fun x => dilateRadius a x j) i y =
      if i = j then radialFactor a j else 0 := by
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) j y).const_mul (radialFactor a j)
  change fderiv ℝ (fun x : Space4 => radialFactor a j * x j) y (Pi.single i 1) = _
  rw [hd.fderiv]
  by_cases hij : i = j <;> simp [hij]

def radialPull (a : ℝ) (g : Space4 → Mat4) (x : Space4) : Mat4 :=
  fun i j => radialFactor a i * radialFactor a j * g (dilateRadius a x) i j

theorem radialPull_tensor (a : ℝ) (g : Space4 → Mat4) (x : Space4) (i j : Fin 4) :
    radialPull a g x i j =
      ∑ k, ∑ l, LocalMetric.partialDeriv (fun y => dilateRadius a y k) i x *
        g (dilateRadius a x) k l * LocalMetric.partialDeriv (fun y => dilateRadius a y l) j x := by
  simp [dilateRadius_partial, radialPull, ite_mul, mul_ite]
  ring

private theorem profile_dilate {a : ℝ} (ha : a ≠ 0) (r : ℝ) : profile a (a*r) = profile 1 r := by
  by_cases hr : r = 0
  · simp [hr, profile]
  · unfold profile
    field_simp

private theorem weight_dilate {a : ℝ} (ha : a ≠ 0) (x : Space4) (k : Fin 4) :
    (radialFactor a k)^2 * weights a (dilateRadius a x) k = a^2 * weights 1 x k := by
  fin_cases k <;> simp [weights, radialFactor, dilateRadius, angular, profile_dilate ha] <;> ring

private theorem coframe_commutes (a : ℝ) (k i : Fin 4) (θ : ℝ) :
    radialFactor a i * coframe k i θ = radialFactor a k * coframe k i θ := by
  by_cases hki : k = i
  · rw [hki]
  · by_cases h : (3 : Fin 4) = k ∧ (2 : Fin 4) = i
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · simp [coframe, transvection, hki, Matrix.single_apply_of_ne _ _ _ _ _ h]

theorem radialPull_metric {a : ℝ} (ha : a ≠ 0) (x : Space4) :
    radialPull a (metric a) x = a^2 • metric 1 x := by
  ext i j
  simp only [radialPull, entry, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hθ : dilateRadius a x 1 = x 1 := by simp [dilateRadius, radialFactor]
  rw [hθ]
  calc
    _ = (radialFactor a i * coframe k i (x 1)) * weights a (dilateRadius a x) k *
        (radialFactor a j * coframe k j (x 1)) := by ring
    _ = coframe k i (x 1) * ((radialFactor a k)^2 * weights a (dilateRadius a x) k) *
        coframe k j (x 1) := by rw [coframe_commutes a k i, coframe_commutes a k j]; ring
    _ = _ := by rw [weight_dilate ha]; ring

/-- The tensor enters the unit chart by pullback and division by a². -/
def rescaledPull (a : ℝ) (g : Space4 → Mat4) (x : Space4) : Mat4 := (a^2)⁻¹ • radialPull a g x

theorem rescaledPull_metric {a : ℝ} (ha : a ≠ 0) (x : Space4) :
    rescaledPull a (metric a) x = metric 1 x := by
  simp [rescaledPull, radialPull_metric ha, smul_smul, ha]

theorem det_metric {a : ℝ} (ha : 0 < a) (x : Space4) (hr : a < x 0) :
    (metric a x).det = (x 0 ^ 3 * Real.sin (x 1) / 8)^2 := by
  have hF := (profile_pos ha hr).ne'
  have hs := det_transvection_of_ne (3:Fin 4) 2 (by decide) (Real.cos (x 1))
  simp [metric, det_mul, hs, det_diagonal, Fin.prod_univ_four, weights, angular]
  field_simp
  ring

theorem volume_density {a : ℝ} (ha : 0 < a) (x : Space4) (hr : a < x 0)
    (hθ : x 1 ∈ Icc 0 Real.pi) :
    Real.sqrt (metric a x).det = x 0 ^ 3 * Real.sin (x 1) / 8 := by
  rw [det_metric ha x hr, Real.sqrt_sq]
  exact div_nonneg (mul_nonneg (pow_nonneg (ha.trans hr).le _) (Real.sin_nonneg_of_mem_Icc hθ))
    (by norm_num)

end Ricci5.EguchiHanson
