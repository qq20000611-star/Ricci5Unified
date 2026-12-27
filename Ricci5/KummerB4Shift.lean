import Ricci5.KummerB4Shear

/-! # Normal transport through order three at one point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

abbrev Shift (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X × Lin (Space X) X × Bi (Space X) X

namespace Shift
def β (b : Shift X) := b.1
def d (b : Shift X) := b.2.1
def dd (b : Shift X) := b.2.2

variable (b : Shift X)
def J := transport b.β
def first : Lin (Space X) X := b.d.comp b.J.toContinuousLinearMap
def K : Bi (Space X) (Space X) :=
  slot2 x y => - (q x • up (b.first (vertical y))) - q y • up (b.first x)
def second : Bi (Space X) X :=
  slot2 x y => b.dd (b.J x) (b.J y) + b.d (b.K x y)
def T : Tri (Space X) (Space X) :=
  slot3 t x y => - (q t • up (b.second (vertical x) (vertical y))) -
    q x • up (b.second t (vertical y)) - q y • up (b.second t x)

omit [FiniteDimensional ℝ X] in
theorem first_apply (x : Space X) : b.first x = b.d (b.J x) := rfl
theorem second_apply (x y : Space X) : b.second x y =
    b.dd (b.J x) (b.J y) + b.d (b.K x y) := rfl
theorem K_apply (x y : Space X) :
    b.K x y = - (q x • up (b.first (vertical y))) - q y • up (b.first x) := rfl
theorem T_apply (t x y : Space X) :
    b.T t x y = - (q t • up (b.second (vertical x) (vertical y))) -
      q x • up (b.second t (vertical y)) - q y • up (b.second t x) := rfl

omit [FiniteDimensional ℝ X] in
@[simp] theorem q_J (x : Space X) : q (b.J x) = q x := q_transport _ _
omit [FiniteDimensional ℝ X] in
@[simp] theorem J_up (x : X) : b.J (up x) = up x := transport_up _ _
@[simp] theorem q_K (x y : Space X) : q (b.K x y) = 0 := by simp [K_apply]
@[simp] theorem q_T (t x y : Space X) : q (b.T t x y) = 0 := by simp [T_apply]
@[simp] theorem K_vv (x y : Space X) : b.K (vertical x) (vertical y) = 0 := by simp [K_apply]

omit [FiniteDimensional ℝ X] in
theorem swap (f : Lin (Space X) X) (x y : Space X) :
    q x • up (f (vertical y)) + q y • up (f x) =
    q y • up (f (vertical x)) + q x • up (f y) := by
  have e (t : Space X) : up (f t) = q t • up (f axis) + up (f (vertical t)) := by
    conv => lhs; rw [decompose t]
    simp only [map_add,map_smul]
  rw [e x,e y]
  module

theorem sym (x y : Space X) : b.K x y = b.K y x := by
  rw [K_apply,K_apply,←neg_add',←neg_add',swap]

def Sym (b : Shift X) := ∀ x y, b.dd x y = b.dd y x

theorem sym_second (s : b.Sym) (x y : Space X) : b.second x y = b.second y x := by
  rw [second_apply,second_apply,s,b.sym]

theorem sym_left (s : b.Sym) (t x y : Space X) : b.T t x y = b.T x t y := by
  have e := swap (b.second.flip (vertical y)) t x
  simp only [ContinuousLinearMap.flip_apply] at e
  rw [T_apply,T_apply,b.sym_second s t x,←neg_add',←neg_add',e]
  abel

theorem sym_right (s : b.Sym) (t x y : Space X) : b.T t x y = b.T t y x := by
  rw [T_apply,T_apply,b.sym_second s (vertical x) (vertical y)]
  have e := swap (b.second t) x y
  rw [sub_sub,sub_sub,e]

def chart (s : b.Sym) : Change (Space X) where
  J := b.J
  K := b.K
  T := b.T
  sym := b.sym
  sym₁ := b.sym_left s
  sym₂ := b.sym_right s

end Shift

end Ricci5.Kummer.Residual
