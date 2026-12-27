import Ricci5.KummerBochnerPair

/-! # The inverse-metric Koszul expression and the two cross terms -/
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

def atGrad (g : Ix → Ix → Jet a) (p : Row) (i j : Ix) :=
  ∑ l, gradient a p l * (g i j).d l

def slot (g : Ix → Ix → Jet a) (p : Row) (i k : Ix) :=
  ∑ j, (∑ l, a k l * (g i j).d l) * p j

def christ (g : Ix → Ix → Jet a) (p : Row) (i k : Ix) :=
  (slot g p i k + slot g p k i - atGrad g p i k) / 2

def price (g : Ix → Ix → Jet a) (D : Square) (l : Ix) :=
  ∑ i, ∑ k, (g i k).d l * D i k

theorem price_trace (g : Ix → Ix → Jet a) (D : Square) (p : Row) :
    (∑ i, ∑ j, a i j * price g D i * p j) = tracePair D (atGrad g p) := by
  have b i : (∑ j, a i j * price g D i * p j) = gradient a p i * price g D i := by
    unfold gradient
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [b]
  simp only [price,tracePair,atGrad,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem slot_trace (h : Symm a) (g : Ix → Ix → Jet a) (D : Square) (p : Row) :
    (∑ i, ∑ j, pairing a (g i j).d (D i) * p j) = 2 * tracePair D (slot g p) := by
  have b i j : pairing a (g i j).d (D i) =
      ∑ k, 2 * (∑ l, a k l * (g i j).d l) * D i k := by
    unfold pairing
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [h l k]; ring
  simp only [tracePair,slot,b,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem square_trace (g : Ix → Ix → Jet a) {D : Square} (d : Symm D) (p : Row) :
    2 * tracePair D (christ g p) =
      2 * tracePair D (slot g p) - tracePair D (atGrad g p) := by
  have r : (∑ i, ∑ j, D i j * slot g p j i) = tracePair D (slot g p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [d i j]
  have e i j : 2 * (D i j * christ g p i j) = D i j * slot g p i j +
      D i j * slot g p j i - D i j * atGrad g p i j := by unfold christ; ring
  unfold tracePair at *
  conv => lhs; simp only [Finset.mul_sum,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,r]
  ring

end Ricci5.Bochner
