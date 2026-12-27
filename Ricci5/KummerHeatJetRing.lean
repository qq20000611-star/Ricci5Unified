import Ricci5.KummerHeatJetPair
import Mathlib.Algebra.Ring.MinimalAxioms

/-! # The commutative algebra of diffusion jets at a point -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatJet

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Compensate
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

@[ext] structure Jet (a : Square) where
  v : ℝ
  d : Row
  op : ℝ

namespace Jet
variable {a : Square}

instance : Zero (Jet a) := ⟨⟨0,0,0⟩⟩
instance : One (Jet a) := ⟨⟨1,0,0⟩⟩
instance : Add (Jet a) := ⟨fun x y => ⟨x.v+y.v,x.d+y.d,x.op+y.op⟩⟩
instance : Neg (Jet a) := ⟨fun x => ⟨-x.v,-x.d,-x.op⟩⟩
instance : Mul (Jet a) := ⟨fun x y =>
  ⟨x.v*y.v,y.v • x.d + x.v • y.d,x.v*y.op+x.op*y.v-pairing a x.d y.d⟩⟩

@[simp] theorem zero_v : (0 : Jet a).v = 0 := rfl
@[simp] theorem zero_d : (0 : Jet a).d = 0 := rfl
@[simp] theorem zero_op : (0 : Jet a).op = 0 := rfl
@[simp] theorem one_v : (1 : Jet a).v = 1 := rfl
@[simp] theorem one_d : (1 : Jet a).d = 0 := rfl
@[simp] theorem one_op : (1 : Jet a).op = 0 := rfl

variable (x y w : Jet a)

@[simp] theorem add_v : (x+y).v = x.v+y.v := rfl
@[simp] theorem add_d : (x+y).d = x.d+y.d := rfl
@[simp] theorem add_op : (x+y).op = x.op+y.op := rfl
@[simp] theorem neg_v : (-x).v = -x.v := rfl
@[simp] theorem neg_d : (-x).d = -x.d := rfl
@[simp] theorem neg_op : (-x).op = -x.op := rfl
@[simp] theorem mul_v : (x*y).v = x.v*y.v := rfl
theorem mul_d : (x*y).d = y.v • x.d + x.v • y.d := rfl
theorem mul_op : (x*y).op = x.v*y.op+x.op*y.v-pairing a x.d y.d := rfl

instance : CommRing (Jet a) := by
  apply CommRing.ofMinimalAxioms
  · intros; ext <;> simp [add_assoc]
  · intros; ext <;> simp
  · intros; ext <;> simp
  · intro x y w
    apply Jet.ext
    · simp [mul_assoc]
    · funext j
      simp [mul_d]; ring
    · simp only [mul_op,mul_d,mul_v,pairing_left]
      rw [pairing_comm a x.d (_ + _),pairing_left,pairing_comm a y.d x.d,pairing_comm a w.d x.d]
      ring
  · intro x y
    apply Jet.ext
    · exact mul_comm x.v y.v
    · exact add_comm _ _
    · rw [mul_op,mul_op,pairing_comm]; ring
  · intro x
    ext <;> simp [mul_d,mul_op,pairing]
  intro x y w
  apply Jet.ext
  · exact mul_add x.v y.v w.v
  · funext j
    simp [mul_d]; ring
  · simp only [mul_op,add_op,add_v,add_d,pairing_add]
    ring

end Jet

end Ricci5.HeatJet
