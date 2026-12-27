import Ricci5.KummerB4Evolution

/-! # One taper for both shifts and the alternating parameter term -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def alternating (D : Bi P X) (pq pt : P) := D pt pq - D pq pt

omit [FiniteDimensional ℝ X] in
theorem shared_mixed (V : Lin P X) (D : Bi P X) (pq pt mixed : P) :
    (D pt pq + V mixed) - (D pq pt + V mixed) = alternating D pq pt := by
  rw [add_sub_add_right_eq_sub]; rfl

def cutD (k : ℝ) (dk : Dual (Space X)) (b : X) (d : Lin (Space X) X) : Lin (Space X) X :=
  dk.smulRight b + k • d

omit [FiniteDimensional ℝ X] in
theorem cutD_apply (k : ℝ) (dk : Dual (Space X)) (b : X)
    (d : Lin (Space X) X) (x : Space X) : cutD k dk b d x = dk x • b + k • d x := rfl

namespace Shift
variable (b : Shift X) (c : X) (dc : Lin (Space X) X)
  (k kt : ℝ) (dk : Dual (Space X))

def bracket := dc (up b.β) - b.d (up c)
def cut (ddk : Form (Space X)) : Shift X :=
  (k • b.β,cutD k dk b.β b.d,
    slot2 x y => ddk x y • b.β + dk x • b.d y + dk y • b.d x + k • b.dd x y)

theorem cut_sym (s : b.Sym) {ddk : Form (Space X)} (e : ∀ x y, ddk x y = ddk y x) :
    (b.cut k dk ddk).Sym := by
  intro x y
  have e₂ : b.2.2 x y = b.2.2 y x := s x y
  simp only [cut,dd,bundle2_apply,e₂,e x y]
  abel

def force (A : X) :=
  k • (A + b.bracket c dc) + kt • b.β - dk axis • c +
    (k^2-k) • b.bracket c dc + k • (dk (up b.β) • c - dk (up c) • b.β)

theorem tapered (ddk : Form (Space X)) {p A : X} (e : p - dc axis = A) :
    (b.cut k dk ddk).twist (kt • b.β + k • p) (k • c) (cutD k dk c dc) =
      b.force c dc k kt dk A := by
  subst A
  simp only [twist,cut,d,β,cutD_apply,force,bracket,map_smul]
  module

theorem tapered_path (ddk : Form (Space X)) (V : Lin P X) (D : Bi P X) (pq pt m : P)
    (e : dc axis = D pq pt + V m) :
    (b.cut k dk ddk).twist (kt • b.β + k • (D pt pq + V m)) (k • c) (cutD k dk c dc) =
      b.force c dc k kt dk (alternating D pq pt) := by
  apply b.tapered
  rw [e,shared_mixed]

end Shift

end Ricci5.Kummer.Residual
