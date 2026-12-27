import Ricci5.KummerPeriodFrame

/-! Uniform control on a concrete period chart. All moduli are
given in terms of changes of the three normalized periods. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

variable {u v : Coeff} {d : ℝ}
def Small (u : Coeff) : Prop := ∀ i, |u i|≤1/8
def Change (u v : Coeff) (d : ℝ) : Prop := ∀ i, |u i-v i|≤d

theorem Small.delta_bounds (h : Small u) : 1/2≤delta u ∧ delta u≤1 := by
  have t (i) : u i*u i≤(1/8:ℝ)*(1/8) := by
    have m := mul_self_le_mul_self (abs_nonneg _) (h i)
    rwa [←abs_mul,abs_of_nonneg (mul_self_nonneg _)] at m
  rw [delta,dotProduct,Fin.sum_univ_three]
  constructor
  · linarith [t 0,t 1,t 2]
  · linarith [mul_self_nonneg (u 0),mul_self_nonneg (u 1),mul_self_nonneg (u 2)]

theorem Small.pos (h : Small u) : 0<delta u :=
  lt_of_lt_of_le (by norm_num) h.delta_bounds.1

theorem Small.half (h : Small u) : 1/2≤root u := by
  have r : (root u)^2=delta u := root_sq h.pos.le
  nlinarith [root_pos h.pos,h.delta_bounds.1]

theorem weight_bounds (u) : 0≤weight u ∧ weight u≤8 := by
  have t : 0≤root u := Real.sqrt_nonneg _
  rw [weight]
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0<1+root u)).mpr (by linarith)⟩

theorem Change.pair (p : Change u v d) (x : Small u) (y : Small v) (i j) :
    |u i*u j-v i*v j|≤d/4 := by
  have hd := (abs_nonneg _).trans (p i)
  rw [show u i*u j-v i*v j=(u i-v i)*u j+v i*(u j-v j) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (p i) (x j) (abs_nonneg _) hd)
    (mul_le_mul (y i) (p j) (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem Change.delta_diff (p : Change u v d) (x : Small u) (y : Small v) :
    |delta u-delta v|≤6*d := by
  have t (i) := abs_le.mp (p.pair x y i i)
  rw [delta,delta,dotProduct,dotProduct,Fin.sum_univ_three,Fin.sum_univ_three]
  exact abs_le.mpr ⟨by linarith [t 0,t 1,t 2],by linarith [t 0,t 1,t 2]⟩

theorem Change.root_diff (p : Change u v d) (x : Small u) (y : Small v) :
    |root u-root v|≤6*d := by
  have k : 1≤root u+root v := by linarith [x.half,y.half]
  have b : (root u-root v)*(root u+root v)=delta u-delta v := by
    rw [mul_comm,← sq_sub_sq,show (root u)^2=delta u from root_sq x.pos.le,
      show (root v)^2=delta v from root_sq y.pos.le]
  apply (le_mul_of_one_le_right (abs_nonneg _) k).trans
  rw [← abs_of_nonneg (show 0≤root u+root v by linarith),←abs_mul,b]
  exact p.delta_diff x y

theorem Change.weight_diff (p : Change u v d) (x : Small u) (y : Small v) :
    |weight u-weight v|≤48*d := by
  have a := root_pos x.pos
  have b := root_pos y.pos
  have h : (weight u-weight v)*((1+root u)*(1+root v))=8*(root v-root u) := by
    unfold weight
    field_simp
    <;> ring
  have k : 1≤(1+root u)*(1+root v) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  apply (le_mul_of_one_le_right (abs_nonneg _) k).trans
  rw [←abs_of_nonneg (show 0≤(1+root u)*(1+root v) by positivity),←abs_mul,
    h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),abs_sub_comm (root v)]
  linarith [p.root_diff x y]

end Ricci5.PeriodMoments.KummerGraph
