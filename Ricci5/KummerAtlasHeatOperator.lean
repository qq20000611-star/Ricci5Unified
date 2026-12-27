import Ricci5.KummerAtlasHeatLeibniz

/-! # Principal defect and lower order terms of a parabolic system in one chart -/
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

structure Coeff (J : Type*) where
  A : Ix → Ix → Field
  B : J → J → Ix → Field
  D : J → J → Field

def trunc : Dir → Word
  | none => []
  | some i => [some i]

@[simp] theorem trunc_degree (o : Dir) : degree (trunc o) < 2 := by
  cases o <;> simp [trunc,cost]

def first : Dir → Field → Field
  | none => id
  | some i => ds i

namespace Coeff
variable (q : Coeff J)

def principal (T : ℝ) (F : Field) (z : Y) :=
  rate T F z - ∑ i, ∑ j, q.A i j z * ds i (ds j F) z

def contract (c d : J) (F : Field) (z : Y) :=
  q.D c d z * F z + ∑ i, q.B c d i z * ds i F z

def act (T : ℝ) (U : J → Field) (c : J) (z : Y) :=
  q.principal T (U c) z - ∑ d, q.contract c d (U d) z

def excess (i j : Ix) (z : Y) := q.A i j z - if i = j then 1 else 0

def correction (U : Tower) (z : Y) :=
  ∑ i, ∑ j, q.excess i j z * U [some i,some j] z

omit [Fintype J] in
theorem principal_eq (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M)
    (p : 0 < T) (a : z ∈ slab T) :
    q.principal T (V []) z = P V z - q.correction V z := by
  simp only [principal,P,Tower.two_eq k h n _ _ a,Tower.rate_eq h p a,
    correction,excess,sub_mul,Finset.sum_sub_distrib,second]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

omit [Fintype J] in
theorem principal_add (f : Smooth T F z) (g : Smooth T G z) (p : 0 < T) (a : z ∈ slab T) :
    q.principal T (F+G) z = q.principal T F z + q.principal T G z := by
  simp only [principal,f.rate_add g p a,f.d2_add g,mul_add,Finset.sum_add_distrib]
  ring

omit [Fintype J] in
theorem contract_add (f : Smooth T F z) (g : Smooth T G z) (c d : J) :
    q.contract c d (F+G) z = q.contract c d F z + q.contract c d G z := by
  simp only [contract,Pi.add_apply,f.ds_add g,mul_add,Finset.sum_add_distrib]
  ring

theorem act_add {U V : J → Field} (f : ∀ c, Smooth T (U c) z)
    (g : ∀ c, Smooth T (V c) z) (p : 0 < T) (a : z ∈ slab T) (c : J) :
    q.act T (U+V) c z = q.act T U c z + q.act T V c z := by
  simp only [act,Pi.add_apply,q.principal_add (f _) (g _) p a,q.contract_add (f _) (g _),
    Finset.sum_add_distrib]
  ring

end Coeff

end Ricci5.AtlasHeat
