import Ricci5.KummerHeatJetLift

/-! # Two-index contractions and change of frame in the diffusion jet algebra -/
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

variable {a : Square} {u v : Jet a}

variable {R : Type*} [CommRing R]

def form (g : Ix → Ix → R) (f h : Ix → R) := ∑ i, ∑ j, g i j * f i * h j

def push (g r : Ix → Ix → R) (k l : Ix) :=
  form g (fun i => r i k) (fun j => r j l)

theorem contract_frame (g r : Ix → Ix → R) (f h : Ix → R) :
    form g (fun i => ∑ k, r i k * f k) (fun j => ∑ l, r j l * h l) =
      form (push g r) f h := by
  have d : ∀ i j,
      g i j * (∑ k, r i k * f k) * (∑ l, r j l * h l) =
        ∑ k, ∑ l, g i j * r i k * r j l * f k * h l := by
    intro i j
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [form,push,d,Finset.sum_mul]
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

theorem form_v (g : Ix → Ix → Jet a) (f h : Ix → Jet a) :
    (form g f h).v = form (fun i j => (g i j).v) (fun i => (f i).v) (fun j => (h j).v) := by
  simp [form]

theorem swap {g : Ix → Ix → R} (h : ∀ i j, g i j = g j i) (u v : Ix → R) :
    form g u v = form g v u := by
  unfold form
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]; ring

theorem push_symm {g : Ix → Ix → R} (h : ∀ i j, g i j = g j i) (r : Ix → Ix → R)
    (k l : Ix) : push g r k l = push g r l k := swap h _ _

end Ricci5.HeatJet
