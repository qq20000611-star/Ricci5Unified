import Ricci5.KummerPeriodGraph

/-! A nonsingular square root of the graph Gram matrix and its explicit
inverse. Everything is regular at the flat graph u=0. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

variable {u : Coeff}

def update (u : Coeff) (d : ℝ) : PeriodMatrix := 1 + d • vecMulVec u u
def root (u : Coeff) := Real.sqrt (delta u)
def weight (u : Coeff) := 8/(1+root u)
def frame (u : Coeff) := update u (-weight u)
def coframe (u : Coeff) := update u (weight u/root u)

theorem symmetric (u : Coeff) (d : ℝ) : (update u d)ᵀ=update u d := by
  ext i j
  simp only [transpose_apply,update,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,
    vecMulVec_apply,smul_eq_mul]
  rw [mul_comm (u j)]
  by_cases h : j=i
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem update_mul (u : Coeff) (d e : ℝ) :
    update u d * update u e=update u (d+e+d*e*(u ⬝ᵥ u)) := by
  unfold update
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem root_pos (h : 0<delta u) : 0<root u := Real.sqrt_pos.mpr h

theorem root_sq (h : 0≤delta u) : (root u)^2=1-8*(u ⬝ᵥ u) := Real.sq_sqrt h

theorem weight_mul (h : 0≤delta u) : weight u*(u ⬝ᵥ u)=1-root u := by
  have r : 0≤root u := Real.sqrt_nonneg _
  rw [weight,div_mul_eq_mul_div,div_eq_iff (by positivity : 1+root u≠0)]
  linarith [root_sq h]

theorem frame_square (h : 0≤delta u) : frame u*frame u=gram u := by
  unfold frame
  rw [update_mul]
  change _=update u (-8)
  congr 1
  have r : 0≤root u := Real.sqrt_nonneg _
  have w : weight u*(1+root u)=8 := div_mul_cancel₀ _ (by positivity)
  linear_combination weight u * weight_mul h - w

theorem frame_coframe (h : 0<delta u) : frame u*coframe u=1 := by
  have r := root_pos h
  rw [frame,coframe,update_mul]
  have k : -weight u+weight u/root u+-weight u*(weight u/root u)*(u ⬝ᵥ u)=0 := by
    field_simp
    rw [weight_mul h.le]
    ring
  rw [k,update,zero_smul,add_zero]

theorem coframe_frame (h : 0<delta u) : coframe u*frame u=1 := by
  have p := congrArg Matrix.transpose (frame_coframe h)
  rwa [transpose_mul,frame,coframe,symmetric,symmetric,transpose_one] at p

theorem frame_det (h : 0<delta u) : (frame u).det≠0 := by
  have p := congrArg Matrix.det (frame_coframe h)
  rw [det_mul,det_one] at p
  exact left_ne_zero_of_mul (p.symm ▸ one_ne_zero)

theorem frame_inv (h : 0<delta u) : (frame u)⁻¹=coframe u :=
  Matrix.inv_eq_right_inv (frame_coframe h)

theorem normalized_gram (h : 0<delta u) : coframe u*gram u*(coframe u)ᵀ=1 := by
  rw [← frame_square h.le,← Matrix.mul_assoc,coframe_frame h,Matrix.one_mul]
  rw [show (coframe u)ᵀ=coframe u from symmetric _ _,frame_coframe h]

end Ricci5.PeriodMoments.KummerGraph
