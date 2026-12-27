import Ricci5.KummerA5KernelDecay

/-! # The series of Gaussian images converges absolutely with every spatial derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def imageTerm (p : Params) (h : ℝ) (j : ℕ) (k : ℤ) (x : ℝ) :=
  iteratedDeriv j (gaussian p.a h) (x - k • period)
def kernelJet (p : Params) (h : ℝ) (j : ℕ) (x : ℝ) :=
  ∑' k, imageTerm p h j k x
def periodicKernel (p : Params) (h : ℝ) := kernelJet p h 0

variable {p : Params} {x h D : ℝ}

theorem pay_images (k : ℤ) (w : |x| ≤ D) :
    1 / (1 + |x-k • period|)^2 ≤ (D+2)^2 * pay k := by
  have u : |(k:ℝ)| ≤ |k • period| := by
    rw [zsmul_eq_mul,abs_mul,abs_of_pos period_pos]
    exact le_mul_of_one_le_right (abs_nonneg _) (by unfold period; linarith [Real.pi_gt_three])
  have v : |(k:ℝ)| ≤ D + |x-k • period| := by
    apply u.trans
    simpa only [sub_sub_cancel] using! (abs_sub x (x-k • period)).trans
      (add_le_add w (le_refl _))
  have d := (abs_nonneg _).trans w
  have l : |(k:ℝ)+1/2| ≤ (D+2)*(1+|x-k • period|) := by
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    nlinarith [abs_nonneg (x-k • period)]
  have a : 0 < |(k:ℝ)+1/2| := by
    rcases lt_or_ge k 0 with g|g
    · have q : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith : (k:ℝ)+1/2 < 0)]; linarith
    have q : (0:ℝ) ≤ k := by exact_mod_cast g
    rw [abs_of_pos (by linarith : 0 < (k:ℝ)+1/2)]; linarith
  rw [pay,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ←mul_pow]
  exact pow_le_pow_left₀ a.le l 2

theorem image_bound (p : Params) (s : 0 < h) (j : ℕ) (D : ℝ) :
    ∃ C : ℝ, ∀ k x, |x| ≤ D → ‖imageTerm p h j k x‖ ≤ C * pay k := by
  obtain ⟨A,m,w⟩ := gaussian_decay p s j 2
  refine ⟨A*(D+2)^2,?_⟩
  intro k x v
  rw [imageTerm,Real.norm_eq_abs,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pay_images k v) m)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact w _

theorem image_sum (p : Params) (s : 0 < h) (j : ℕ) (x : ℝ) :
    Summable fun k => imageTerm p h j k x := by
  obtain ⟨C,w⟩ := image_bound p s j |x|
  exact Summable.of_norm_bounded (pay_sum.mul_left C) (fun k => w k x le_rfl)

theorem kernel_diff (p : Params) (s : 0 < h) (j : ℕ) (x : ℝ) :
    HasDerivAt (kernelJet p h j) (kernelJet p h (j+1) x) x := by
  let D := |x|+1
  have w : x ∈ Ioo (-D) D := abs_lt.mp (by unfold D; linarith)
  obtain ⟨C,m⟩ := image_bound p s (j+1) D
  apply hasDerivAt_tsum_of_isPreconnected (g:=imageTerm p h j) (g':=imageTerm p h (j+1))
    (pay_sum.mul_left C) isOpen_Ioo isPreconnected_Ioo _
    (fun k y v => m k y (abs_lt.mpr v).le) w (image_sum p s j x) w
  intro k y _
  have a : ContDiff ℝ (↑(j+1 : ℕ)) (gaussian p.a h) := by unfold gaussian; fun_prop
  have r := (a.differentiable_iteratedDeriv j (Nat.cast_lt.mpr j.lt_succ_self)
    (y-k • period)).hasDerivAt
  simpa only [imageTerm,iteratedDeriv_succ,Function.comp_def,mul_one] using!
    r.comp y ((hasDerivAt_id' y).sub_const (k • period))

theorem kernel_derivatives (p : Params) (s : 0 < h) (j : ℕ) :
    iteratedDeriv j (periodicKernel p h) = kernelJet p h j := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (kernel_diff p s j x).deriv

end Ricci5.Kummer.Terminal
