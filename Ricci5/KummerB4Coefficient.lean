import Ricci5.KummerB4PathChart
import Ricci5.KummerB4Evolution
import Ricci5.KummerB4Reduced

/-! # One coefficient for both shifts, including the common taper -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {ι : Type*} [Fintype ι]


abbrev Coefficient (X P : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  Lin P X × Lin (Space X) (Lin P X) × Bi (Space X) (Lin P X) × Lin P X

namespace Coefficient
variable (B : Coefficient X P) (u : Low P) (v : High P)
def val := B.1
def d := B.2.1
def dd := B.2.2.1
def dt := B.2.2.2

def s : X := B.val u.1
def c : X := B.val u.2.2
def ds : Lin (Space X) X :=
  slot x => B.d x u.1 + q x • B.val u.2.1
def dc : Lin (Space X) X :=
  slot x => B.d x u.2.2 + q x • B.val v.2
def st : X := B.dt u.1 + B.val v.2

def shift : Shift X :=
  (B.s u,B.ds u,
    slot2 x y => B.dd x y u.1 + q x • B.d y u.2.1 + q y • B.d x u.2.1 +
      q x • q y • B.val v.1)

def mixed : X :=
  B.dt u.1 - B.d axis u.2.2 + B.d (up (B.s u)) u.2.2 - B.d (up (B.c u)) u.1

omit [FiniteDimensional ℝ P] in
theorem shift_sym (e : ∀ x y, B.dd x y = B.dd y x) : (B.shift u v).Sym := by
  intro x y
  simp only [shift,Shift.dd,bundle2_apply,e x y,smul_comm (q x) (q y)]
  abel

omit [FiniteDimensional ℝ P] in
theorem force : (B.shift u v).twist (B.st u v) (B.c u) (B.dc u v) = B.mixed u := by
  simp only [Shift.twist,mixed,st,dc,bundle_apply,q_axis,one_smul,q_up,zero_smul,add_zero,
    shift,Shift.β,Shift.d,ds]
  abel
end Coefficient
end Weak

end Ricci5.Kummer.Residual
