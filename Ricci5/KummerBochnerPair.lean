import Ricci5.KummerHeatJetFrame

/-! # The contraction of two covariant Hessians -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

def Symm (a : Square) := ∀ i j, a i j = a j i
def raise (a D : Square) (i j : Ix) := form D (a i) (a j)
def tracePair (D B : Square) := ∑ i, ∑ j, D i j * B i j
def inner (a D B : Square) := tracePair D (raise a B)
def gradient (a : Square) (p : Row) (i : Ix) := ∑ j, a i j * p j
def vals (u : Ix → Jet a) : Row := fun i => (u i).v
def derivs (u : Ix → Jet a) : Square := fun i => (u i).d

theorem trace_add (A D B : Square) : tracePair (A+D) B = tracePair A B + tracePair D B := by
  simp only [tracePair,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem inner_add (a A D B : Square) : inner a (A+D) B = inner a A B + inner a D B :=
  trace_add _ _ _

theorem inner_comm (h : Symm a) (D B : Square) : inner a D B = inner a B D := by
  simp only [inner,tracePair,raise,form,Finset.mul_sum]
  conv =>
    lhs
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv =>
    lhs
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [h k i,h l j]; ring

theorem inner_pair (h : Symm a) (D B : Square) :
    (∑ i, ∑ j, a i j * pairing a (D i) (B j)) = 2 * inner a D B := by
  simp only [pairing_symm h,inner,tracePair,raise,form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Bochner
