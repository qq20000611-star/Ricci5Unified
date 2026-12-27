import Ricci5.KummerParametrixSolver

/-! # A zero-initial solver for systems with a small loss in the source norm -/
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

def total (f : I → Field) (R : (I → Tower) → I → Field) (g : I → Field) :=
  f + R (solve g)

structure Small (T α M C : ℝ) (R : (I → Tower) → I → Field) : Prop where
  zero : R 0 = 0
  nn : 0 ≤ C
  lipschitz : ∀ ⦃U V K⦄, Control T α M U → Control T α M V →
    Control T α K (U-V) → Source T α (C*K) (R U-R V)

def budget (α M : ℝ) := cost₂ α * (2*M)

structure Solved (T α M : ℝ) (f : I → Field) (R : (I → Tower) → I → Field)
    (U : I → Tower) : Prop where
  control : Control T α (budget α M) U
  equation : ∀ i, EqOn (P (U i)) ((f+R U) i) (slab T)

namespace Small

theorem maps (h : Small T α M C R) (v : Control T α K P₁) (w : K ≤ M) :
    Source T α (C*K) (R P₁) := by
  have u := (Control.zero (I:=I) T α).mono (v.nn.trans w)
  have b := h.lipschitz (v.mono w) u (K:=K) (by simpa using v)
  simpa only [h.zero,sub_zero] using b

theorem contraction (h : Small T α (budget α M) C R) (x : Window T α δ)
    (a : Source T α M f) (s : C*cost₂ α ≤ 1/2) :
    Contraction T α M (total f R) := by
  have p : 0 ≤ budget α M := mul_nonneg (zero_le_one.trans x.cost) (by linarith [a.nn])
  constructor
  · have y := h.maps (x.solutions (Source.zero (I:=I) T x.frac)) (by simpa using p)
    have e : R (solve (0:I → Field)) = 0 :=
      Source.eq_zero (T:=T) (α:=α) (by simpa using y)
    simpa only [total,e,add_zero] using a
  intro u v K i j l
  have q := h.lipschitz (x.solutions i) (x.solutions j) (x.difference i j l)
  rw [total,total,add_sub_add_left_eq_sub]
  exact q.mono (by rw [←mul_assoc]; nlinarith [l.nn])

theorem exists_solution (h : Small T α (budget α M) C R) (x : Window T α δ)
    (a : Source T α M f) (s : C*cost₂ α ≤ 1/2) :
    ∃ U, Solved T α M f R U := by
  obtain ⟨g,⟨b,e⟩,_⟩ := (h.contraction x a s).fixed x.frac
  refine ⟨solve g,x.solutions b,fun i z y => ?_⟩
  rw [solve,rough_P]
  exact congrFun (congrFun e.symm i) z

end Small

end Ricci5.Parametrix
