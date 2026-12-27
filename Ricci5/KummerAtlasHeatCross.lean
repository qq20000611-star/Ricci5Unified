import Ricci5.KummerAtlasHeatOperator

/-! # Exact first order commutator, with no symmetry convention on the coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} [Fintype J]

namespace Coeff
variable (q : Coeff J)

def cross (F : Field) (i : Ix) (z : Y) :=
  ∑ j, (q.A i j z + q.A j i z) * ds j F z

omit [Fintype J] in
theorem principal_mul (f : Smooth T F z) (g : Smooth T G z) (p : 0 < T) (a : z ∈ slab T) :
    q.principal T (F*G) z = F z * q.principal T G z + q.principal T F z * G z -
      ∑ i, q.cross F i z * ds i G z := by
  have r : (∑ i, ∑ j, q.A i j z * ds i F z * ds j G z) =
      ∑ i, ∑ j, q.A j i z * ds j F z * ds i G z := Finset.sum_comm
  have e (i j : Ix) :
      q.A i j z * ds i (ds j (F*G)) z =
        (q.A i j z * ds i (ds j F) z * G z + q.A i j z * ds j F z * ds i G z) +
        (q.A i j z * ds i F z * ds j G z + F z * (q.A i j z * ds i (ds j G) z)) := by
    rw [f.d2_mul g]; ring
  simp only [principal,f.rate_mul g p a,e,Finset.sum_add_distrib,cross,Finset.sum_mul,
    add_mul]
  rw [r]
  simp only [mul_sub,sub_mul,Finset.sum_mul,Finset.mul_sum]
  ring

omit [Fintype J] in
theorem contract_mul (f : Smooth T F z) (g : Smooth T G z) (c d : J) :
    q.contract c d (F*G) z = q.contract c d F z * G z +
      ∑ i, q.B c d i z * F z * ds i G z := by
  simp only [contract,Pi.mul_apply,f.ds_mul g,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul,
    mul_assoc]
  ring

def offset (T : ℝ) (F : J → Field) (c : J) : Dir → Field
  | none => q.act T F c
  | some i => fun z => -q.cross (F c) i z - ∑ d, q.B c d i z * F d z

theorem act_mul {b : J → Field} (f : ∀ c, Smooth T (b c) z) (g : Smooth T G z)
    (p : 0 < T) (a : z ∈ slab T) (c : J) :
    q.act T (fun d => b d*G) c z =
      b c z * q.principal T G z + ∑ o, q.offset T b c o z * first o G z := by
  simp only [Fintype.sum_option,first,id,offset,act,q.principal_mul (f _) g p a,
    q.contract_mul (f _) g,Finset.sum_add_distrib,sub_mul,neg_mul,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun d i => q.B c d i z * b d z * ds i G z)]
  ring

end Coeff

end Ricci5.AtlasHeat
