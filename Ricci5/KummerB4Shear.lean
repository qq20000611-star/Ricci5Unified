import Ricci5.KummerB4Reframe

/-! # The axial shear and its material frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Space (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := ℝ × X
def q : Dual (Space X) := ContinuousLinearMap.fst ℝ ℝ X
def v : Lin (Space X) X := ContinuousLinearMap.snd ℝ ℝ X
def up : Lin X (Space X) := ContinuousLinearMap.inr ℝ ℝ X
def axis : Space X := (1,0)
def vertical : Lin (Space X) (Space X) := (up (X:=X)).comp v

@[simp] theorem q_axis : q (axis : Space X) = 1 := rfl
@[simp] theorem v_axis : v (axis : Space X) = 0 := rfl
@[simp] theorem q_up (x : X) : q (up x) = 0 := rfl
@[simp] theorem v_up (x : X) : v (up x) = x := rfl
@[simp] theorem q_vertical (x : Space X) : q (vertical x) = 0 := rfl
@[simp] theorem v_vertical (x : Space X) : v (vertical x) = v x := rfl
@[simp] theorem vertical_up (x : X) : vertical (up x) = up x := rfl
@[simp] theorem vertical_axis : vertical (axis : Space X) = 0 := rfl

theorem decompose (x : Space X) : x = q x • axis + vertical x := by
  ext <;> simp [q,v,axis,vertical,up]

theorem space_ext {x y : Space X} (e : q x = q y) (h : v x = v y) : x = y :=
  Prod.ext e h

def shear (b : X) : Lin (Space X) (Space X) :=
  ContinuousLinearMap.id ℝ _ + (q (X:=X)).smulRight (up b)

theorem shear_apply (b : X) (x : Space X) : shear b x = x + q x • up b := rfl
@[simp] theorem q_shear (b : X) (x : Space X) : q (shear b x) = q x := by
  simp [shear_apply]
@[simp] theorem v_shear (b : X) (x : Space X) : v (shear b x) = v x + q x • b := by
  simp [shear_apply]
@[simp] theorem shear_up (b x : X) : shear b (up x) = up x := by simp [shear_apply]
@[simp] theorem shear_zero : shear (0:X) = ContinuousLinearMap.id ℝ (Space X) := by
  apply ContinuousLinearMap.ext
  intro x
  simp [shear_apply]

theorem shear_comp (a b : X) (x : Space X) : shear a (shear b x) = shear (a+b) x := by
  apply space_ext
  · simp
  simp only [v_shear,q_shear,smul_add]
  abel

/-- The derivative of the coordinate map going from the split basis to
    material product coordinates. It sends the first vector to n. -/
def transport (b : X) : Space X ≃L[ℝ] Space X :=
  ContinuousLinearEquiv.equivOfInverse (shear (-b)) (shear b)
    (fun x => by simp [shear_comp]) (fun x => by simp [shear_comp])

theorem transport_apply (b : X) (x : Space X) : transport b x = x - q x • up b := by
  change shear (-b) x = _
  rw [shear_apply,map_neg,smul_neg,sub_eq_add_neg]
@[simp] theorem q_transport (b : X) (x : Space X) : q (transport b x) = q x := q_shear _ _
@[simp] theorem transport_up (b x : X) : transport b (up x) = up x := shear_up _ _
@[simp] theorem shear_transport (b : X) (x : Space X) : shear b (transport b x) = x :=
  (transport b).symm_apply_apply x

theorem up_v (x : Space X) : up (v x) = vertical x := rfl

end Ricci5.Kummer.Residual
