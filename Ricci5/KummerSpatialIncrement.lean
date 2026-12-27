import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! Translation quotients on a chart. The row of a variable-coefficient
operator stays at the base point. Its difference quotient acts on the
translated jet, so there is no derivative of the highest unknown jet. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Spatial
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x v : X} {t : ℝ}

def inc (f : X → Y) (v : X) (t : ℝ) (x : X) : Y :=
  t⁻¹ • (f (x + t • v) - f x)

theorem row_increment (A : X → Y →L[ℝ] Z) (w : X → Y) (f : X → Z)
    (h : A x (w x) = f x) (ht : A (x + t • v) (w (x + t • v)) = f (x + t • v)) :
    A x (inc w v t x) = inc f v t x - inc A v t x (w (x + t • v)) := by
  simp only [inc, ← h, ← ht, map_smul, map_sub, smul_apply, sub_apply, ← smul_sub]
  congr 1
  abel

theorem inc_derivative {f : X → Y} (h : DifferentiableAt ℝ f x)
    (ht : DifferentiableAt ℝ f (x + t • v)) :
    fderiv ℝ (inc f v t) x = inc (fderiv ℝ f) v t x :=
  (((hasFDerivAt_comp_add_right (t • v)).mpr ht.hasFDerivAt).sub
    h.hasFDerivAt |>.const_smul (t⁻¹)).fderiv

theorem inc_second {f : X → Y} (h : ContDiffAt ℝ 2 f x)
    (ht : ContDiffAt ℝ 2 f (x + t • v)) :
    fderiv ℝ (fderiv ℝ (inc f v t)) x = inc (fderiv ℝ (fderiv ℝ f)) v t x := by
  have e : fderiv ℝ (inc f v t) =ᶠ[𝓝 x] inc (fderiv ℝ f) v t := by
    filter_upwards [h.eventually (by norm_num),
      (continuousAt_id.add continuousAt_const).eventually (ht.eventually (by norm_num))]
      with y hy hy'
    exact inc_derivative (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  rw [e.fderiv_eq]
  apply inc_derivative
  · exact (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  · exact (ht.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)

theorem inc_tendsto {f : X → Y} (h : DifferentiableAt ℝ f x) (v : X) :
    Tendsto (fun n : ℕ => inc f v (n : ℝ)⁻¹ x) atTop (𝓝 (fderiv ℝ f x v)) := by
  have top : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [inc, inv_inv] using h.hasFDerivAt.lim v (c:=fun n : ℕ => (n : ℝ)) top

theorem gain_one [FiniteDimensional ℝ X] {U : Set X} (op : IsOpen U)
    {f : X → Y} {k : ℕ} (df : DifferentiableOn ℝ f U)
    (reg : ∀ v : X, ‖v‖ ≤ 1 → ContDiffOn ℝ k (fun x => fderiv ℝ f x v) U) :
    ContDiffOn ℝ (k+1 : ℕ) f U := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen op]
  refine ⟨df,by simp,contDiffOn_clm_apply.mpr ?_⟩
  intro v
  by_cases hv : v = 0
  · simp only [hv,map_zero]
    exact contDiffOn_const
  have h := norm_pos_iff.mpr hv
  have b : ‖‖v‖⁻¹ • v‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ h.ne']
  apply (contDiffOn_const (c:=‖v‖) |>.smul (reg _ b)).congr
  intro x _
  simp [map_smul,smul_smul,h.ne']

end Ricci5.Kummer.Spatial
