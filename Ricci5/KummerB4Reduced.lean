import Ricci5.KummerB4Transport

/-! # Independence of the second axial derivative of the shear -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Shift
variable (b : Shift X)

omit [FiniteDimensional ℝ X] in
theorem J_vertical (x : Space X) : b.J (vertical x) = vertical x := b.J_up _

/-- Fill the unused slot by zero. -/
def reduced : Shift X :=
  (b.β,b.d,slot2 x y => b.dd x y - q x • (q y • b.dd axis axis))

theorem reduced_dd (x y : Space X) :
    b.reduced.dd x y = b.dd x y - q x • (q y • b.dd axis axis) := rfl

theorem reduced_axial : b.reduced.dd axis axis = 0 := by simp [reduced_dd]
theorem reduced_sym (s : b.Sym) : b.reduced.Sym := by
  intro x y
  rw [reduced_dd,reduced_dd,s x y,smul_comm (q x)]


theorem normal_ext {a : Shift X}
    (e : a.first = b.first) (f : ∀ t x, a.second t (vertical x) = b.second t (vertical x)) :
    a.normal = b.normal := by
  have hb : a.normal.B = b.normal.B := by
    apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y
    simp only [normal_B,e]
  have hc : a.normal.C = b.normal.C := by
    apply ContinuousLinearMap.ext; intro t
    apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y
    simp only [normal_C,f]
  exact Prod.ext (show a.normal.A = b.normal.A from rfl) (Prod.ext hb hc)

theorem reduced_K : b.reduced.K = b.K := by
  have e : b.reduced.first = b.first := rfl
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  simp only [K_apply,e]

theorem reduced_normal : b.reduced.normal = b.normal := by
  apply normal_ext _ (show b.reduced.first = b.first from rfl)
  intro x y
  have j : b.reduced.J = b.J := rfl
  have d : b.reduced.d = b.d := rfl
  simp only [second_apply,reduced_dd,J_vertical,q_vertical,zero_smul,smul_zero,sub_zero,j,d,reduced_K]

theorem reduced_split (g : Jet (Space X)) : b.reduced.split g = b.split g := by
  have j : b.reduced.J = b.J := rfl
  simp only [split,reduced_normal,j,reduced_K]

end Shift

end Ricci5.Kummer.Residual
