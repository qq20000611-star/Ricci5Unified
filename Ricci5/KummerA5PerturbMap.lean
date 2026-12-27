import Ricci5.KummerA5Perturb

/-! # The bounded matrix perturbation and componentwise inverse on the finite product -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern} {P : Coefficients ι}
  {G L : ℝ}

def perturbCost (p : Params) (ι : Type) [Fintype ι] (G L : ℝ) :=
  rowPrice ι * (G+p.R^2 * L)

theorem Coefficients.perturb_add (P : Coefficients ι) (p : Params) (U V : Vector ι) (i : ι) :
    P.perturb p (U+V) i = P.perturb p U i + P.perturb p V i := by
  ext x; simp only [perturb_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]; ring
theorem Coefficients.perturb_smul (P : Coefficients ι) (p : Params) (r : ℝ) (U : Vector ι)
    (i : ι) : P.perturb p (r • U) i = r • P.perturb p U i := by
  ext x
  simp only [perturb_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm _ r,mul_add,Finset.mul_sum]

namespace Coefficients.Controlled
variable (a : P.Controlled p b G L)

theorem cost_nn (a : P.Controlled p b G L) : 0 ≤ perturbCost p ι G L := by
  have := a.global_nn; have := a.local_nn; have := row_pos ι
  unfold perturbCost; positivity

def Dlin : Solution p b ι →ₗ[ℝ] Forcing p b ι where
  toFun e i := (a.datum e i).pack
  map_add' e v := by
    funext i; apply Y.ext
    intro x h
    refine ((a.datum (e+v) i).read h).symm.trans ?_
    change P.perturb p (fields e+fields v) i x =
      (a.datum e i).pack.src x + (a.datum v i).pack.src x
    rw [perturb_add,Pi.add_apply,(a.datum e i).read h,(a.datum v i).read h]
  map_smul' c v := by
    funext i; apply Y.ext
    intro x h
    refine ((a.datum (c • v) i).read h).symm.trans ?_
    change P.perturb p (c • fields v) i x = c • (a.datum v i).pack.src x
    rw [perturb_smul,Pi.smul_apply,(a.datum v i).read h]

theorem D_bound (e : Solution p b ι) : ‖a.Dlin e‖ ≤ perturbCost p ι G L * ‖e‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg a.cost_nn (norm_nonneg _))]
  intro i
  have := a.local_nn; have := a.global_nn; have := row_pos ι
  apply ((a.datum e i).norm_le
    (a.outer (norm_nonneg e) (fun j => (e j).deriv) (X.global_pi e) i) (by positivity)
    (a.gain e i) (by positivity)).trans_eq
  unfold perturbCost; ring

def Dmap : Solution p b ι →L[ℝ] Forcing p b ι :=
  a.Dlin.mkContinuous _ a.D_bound

theorem Dmap_eq (e : Solution p b ι) (i : ι) :
    EqOn (P.perturb p (fields e) i) (a.Dmap e i).src p.strip :=
  (a.datum e i).read

theorem D_norm : ‖a.Dmap‖ ≤ perturbCost p ι G L :=
  a.Dmap.opNorm_le_bound a.cost_nn a.D_bound

end Coefficients.Controlled

def Jvec (p : Params) (b : Pattern) (ι : Type) [Fintype ι] :
    Forcing p b ι →L[ℝ] Solution p b ι :=
  ContinuousLinearMap.pi fun i => (J p b).comp (ContinuousLinearMap.proj i)

theorem Jvec_apply (F : Forcing p b ι) (i : ι) : Jvec p b ι F i = J p b (F i) := rfl

theorem Jvec_norm (p : Params) (b : Pattern) (ι : Type) [Fintype ι] :
    ‖Jvec p b ι‖ ≤ ‖J p b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun F =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
  exact (J_bound (F i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm F i) (norm_nonneg _))

end Ricci5.Kummer.Terminal
