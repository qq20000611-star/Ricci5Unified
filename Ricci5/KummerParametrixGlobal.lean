import Ricci5.KummerParametrixRows

/-! # Existence for finite arrays on the entire prescribed time interval -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

variable {J : Type*} [Fintype J] {a : I → J → Term I T α}

def Equation (a : I → J → Term I T α) (f : I → Field) (U : I → Tower) :=
  ∀ i, ∀ z ∈ slab T, P (U i) z = f i z + ∑ j, (a i j).apply U z

def iterate (B : ℝ) (a : I → J → Term I T α) (f g : I → Field) :=
  f + matrix a (response B g)

structure Scheme (a : I → J → Term I T α) (δ B C : ℝ) : Prop where
  interval : Range T α δ B
  changes : Timeless a
  cost : ∀ i, ∑ j, (a i j).price δ ≤ C
  nn : 0 ≤ C
  contraction : 2*C*roughCost B α ≤ 1/2

namespace Scheme
variable (q : Scheme a δ B C)
include q

theorem first (s : Source T α M f) :
    Graded T α δ M (iterate B a f 0) := by
  have v := q.interval.solve (Graded.zero (I:=I) T δ q.interval.frac)
  have x := (graded_matrix q.interval v q.changes q.cost q.nn).full
  simp only [mul_zero] at x
  rw [iterate,x.eq_zero,add_zero]
  exact s.graded q.interval.pos q.interval.start

theorem step (x : Graded T α δ M g) (y : Graded T α δ N l) (d : Graded T α δ K (g-l)) :
    Graded T α δ (K/2) (iterate B a f g - iterate B a f l) := by
  rw [iterate,iterate,add_sub_add_left_eq_sub,matrix_sub]
  apply (graded_matrix q.interval (q.interval.difference x y d) q.changes q.cost q.nn).mono
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right q.contraction d.nn).trans_eq (by ring)

theorem exists_prefix (s : Source T α M f) :
    ∃ U, Prefix T α δ (roughCost B α*(2*M)) U ∧ Equation a f U := by
  obtain ⟨g,b,x⟩ := Graded.fixed q.interval.frac (q.first s)
    (fun _ _ _ i j k => q.step i j k)
  refine ⟨response B g,q.interval.solve b,fun i z h => ?_⟩
  have r := congrFun (congrFun x i) z
  rw [iterate,Pi.add_apply,Pi.add_apply,matrix,localize,ext_eq _ h] at r
  rw [response,rough_P]
  exact r.symm

theorem solve (s : Source T α M f) :
    ∃ U, Control T α (gain δ T*(2*roughCost B α)*M) U ∧ Equation a f U := by
  obtain ⟨U,b,e⟩ := q.exists_prefix s
  refine ⟨U,?_,e⟩
  rw [show gain δ T*(2*roughCost B α)*M = gain δ T*(roughCost B α*(2*M)) by ring]
  exact b.2 T (right_mem_Icc.mpr q.interval.start)

end Scheme

end Ricci5.Parametrix
