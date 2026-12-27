import Ricci5.LocalHolderCalculus
import Mathlib.Tactic

/-! Local Hölder coefficients continued to a fixed value outside a ball.
Both the supremum oscillation and the two-point seminorm are controlled.
The constants use unit rescaled coordinates. -/
noncomputable section
open Set Metric
namespace Ricci5.Analysis
variable {X : Type*} [PseudoMetricSpace X]

def unitCutoff (o p : X) : ℝ := max 0 (min 1 (2-dist p o))

theorem unitCutoff_range (o p : X) : unitCutoff o p∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem unitCutoff_one (o : X) {p : X} (h : dist p o≤1) : unitCutoff o p=1 := by
  unfold unitCutoff; rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem unitCutoff_zero (o : X) {p : X} (h : 2≤dist p o) : unitCutoff o p=0 := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem unitCutoff_holder (o x y : X) {α : ℝ} (ha : 0≤α) (h1 : α≤1) :
    |unitCutoff o x-unitCutoff o y|≤dist x y^α := by
  by_cases near : dist x y≤1
  · have d : |unitCutoff o x-unitCutoff o y|≤dist x y := by
      have a := dist_triangle x y o
      have b := dist_triangle y x o
      rw [dist_comm y x] at b
      simp only [unitCutoff,max_def,min_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [dist_nonneg (x:=x) (y:=y)]
    exact d.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg near ha h1)
  · have d : |unitCutoff o x-unitCutoff o y|≤1 := by
      have a := unitCutoff_range o x
      have b := unitCutoff_range o y
      rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
    exact d.trans (Real.one_le_rpow (le_of_not_ge near) ha)

def freezeOutside (o : X) (c : ℝ) (A : X → ℝ) (p : X) := c + unitCutoff o p*(A p-c)

theorem freezeOutside_control (o : X) {A : X → ℝ} {c M K α : ℝ}
    (ha : 0≤α) (h1 : α≤1) (hM : 0≤M) (hK : 0≤K)
    (osc : ∀ p∈ball o 3, |A p-c|≤M)
    (loc : ∀ p∈ball o 3, ∀ q∈ball o 3, |A p-A q|≤K*dist p q^α) :
    (∀ p, |freezeOutside o c A p-c|≤M) ∧
    (∀ p q, |freezeOutside o c A p-freezeOutside o c A q|≤(K+M)*dist p q^α) ∧
    (∀ p∈closedBall o 1, freezeOutside o c A p=A p) ∧
    (∀ p, 2≤dist p o → freezeOutside o c A p=c) := by
  let ext := freezeOutside o c A
  have zero (p : X) (hp : 2≤dist p o) : ext p=c := by simp [ext,freezeOutside,unitCutoff_zero o hp]
  have inside (p : X) (hp : p∉ball o 3) : 2≤dist p o := by
    rw [mem_ball,not_lt] at hp; linarith
  have chi (p : X) : |unitCutoff o p|≤1 := by rw [abs_of_nonneg (unitCutoff_range o p).1]; exact (unitCutoff_range o p).2
  have cross (p q : X) (hp : p∈ball o 3) (hq : q∉ball o 3) :
      |ext p-ext q|≤(K+M)*dist p q^α := by
    have hh := unitCutoff_holder o p q ha h1
    rw [unitCutoff_zero o (inside q hq),sub_zero] at hh
    rw [zero q (inside q hq)]
    change |c+unitCutoff o p*(A p-c)-c|≤_
    rw [add_sub_cancel_left,abs_mul]
    have h := mul_le_mul hh (osc p hp) (abs_nonneg _) (Real.rpow_nonneg dist_nonneg α)
    nlinarith [mul_nonneg hK (Real.rpow_nonneg (dist_nonneg (x:=p) (y:=q)) α)]
  refine ⟨fun p => ?_,fun p q => ?_,fun p hp => ?_,zero⟩
  · by_cases hp : p∈ball o 3
    · change |c+unitCutoff o p*(A p-c)-c|≤_
      rw [add_sub_cancel_left,abs_mul]
      exact (mul_le_mul (chi p) (osc p hp) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [show freezeOutside o c A p=c from zero p (inside p hp),sub_self,abs_zero]; exact hM
  · change |ext p-ext q|≤_
    by_cases hp : p∈ball o 3
    · by_cases hq : q∈ball o 3
      · have eqn : ext p-ext q=unitCutoff o p*(A p-A q)+(unitCutoff o p-unitCutoff o q)*(A q-c) := by
          unfold ext freezeOutside; ring
        rw [eqn]
        have a := mul_le_mul (chi p) (loc p hp q hq) (abs_nonneg _) zero_le_one
        have b := mul_le_mul (unitCutoff_holder o p q ha h1) (osc q hq) (abs_nonneg _) (Real.rpow_nonneg dist_nonneg α)
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        nlinarith
      · exact cross p q hp hq
    · by_cases hq : q∈ball o 3
      · rw [abs_sub_comm,dist_comm]; exact cross q p hq hp
      · rw [zero p (inside p hp),zero q (inside q hq),sub_self,abs_zero]
        exact mul_nonneg (add_nonneg hK hM) (Real.rpow_nonneg dist_nonneg α)
  · simp [freezeOutside,unitCutoff_one o (mem_closedBall.mp hp)]

end Ricci5.Analysis
