import Ricci5.KummerOuterReflected

/-! # Producing the required two reflections without changing terminal values -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

theorem opposite_reflect (x : E) : reflect (-x) = -reflect x := by
  rw [← reflection_apply,map_neg,reflection_apply]

def Signed (s : ℝ) (f : E → ℝ) := (∀ x, f (reflect x) = s * f x) ∧ (∀ x, f (-x) = f x)

theorem projected (s : ℝ) (e : s*s = 1) (F : Field) :
    Symmetric s (averageFlip 1 opposite (averageFlip s inversion F)) := by
  constructor
  · intro z
    have r (x : ℝ) : s * (s * x) = x := by rw [← mul_assoc,e,one_mul]
    simp only [averageFlip,invert_apply,opp_apply,reflect_twice,opposite_reflect,one_mul]
    have u := r (F (z.1,reflect z.2))
    have v := r (F (z.1,-reflect z.2))
    linear_combination -u/2/2 - v/2/2
  intro z
  simp only [averageFlip,opp_apply,neg_neg,one_mul]
  ring

theorem FiniteTrig.preserve (p : FiniteTrig S f) (T : ℝ) (l : MapsTo reflect S S)
    (j : MapsTo Neg.neg S S) (e : s*s = 1) (h : Signed s f) :
    ∃ F, Wave S F ∧ Symmetric s F ∧ ∀ x, F (T,x) = f x := by
  obtain ⟨F,r,b⟩ := p.evolve T
  refine ⟨_,(r.flip inversion l s).flip opposite j 1,projected _ e F,?_⟩
  intro x
  simp only [averageFlip,invert_apply,opp_apply,b,h.1,h.2,←mul_assoc s,e,one_mul]
  ring

theorem Symmetric.scale (h : Symmetric s F) (a : ℝ) :
    Symmetric s (fun z => a * F z) := by
  exact ⟨fun z => by dsimp only; rw [h.1 z,mul_left_comm],fun z => by dsimp only; rw [h.2 z]⟩

theorem Symmetric.sum {I : Type*} {f : I → Field} (p : ∀ i, Symmetric s (f i)) (d : Finset I) :
    Symmetric s fun z => ∑ i ∈ d, f i z := by
  constructor
  · intro z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (p i).1 z
  intro z
  exact Finset.sum_congr rfl fun i _ => (p i).2 z

end Ricci5.Outer
