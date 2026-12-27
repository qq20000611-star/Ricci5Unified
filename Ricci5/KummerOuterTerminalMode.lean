import Ricci5.KummerOuterSymmetry

/-! # Terminal coordinates at a pair of opposite collapse events -/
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

def periods (A : E ≃L[ℝ] E) := {x : E | ∀ i, ∃ k : ℤ, A x i = k * (2*Real.pi)}
def Aligned (A : E ≃L[ℝ] E) := ∀ x, A (reflect x) = reflect (A x)
def channel (A : E ≃L[ℝ] E) (i : Ix) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp A.toContinuousLinearMap

theorem channels (A : E ≃L[ℝ] E) (i : Ix) : Frequency (periods A) (channel A i) :=
  fun _ h => h i

theorem periods_neg (A : E ≃L[ℝ] E) : MapsTo Neg.neg (periods A) (periods A) := by
  intro x h i
  obtain ⟨k,d⟩ := h i
  exact ⟨-k,by simp [d]⟩

theorem Aligned.preserves (h : Aligned A) : MapsTo reflect (periods A) (periods A) := by
  intro x p i
  obtain ⟨k,d⟩ := p i
  rw [h,reflect_apply,d,reflectSign]
  split
  · exact ⟨k,one_mul _⟩
  exact ⟨-k,by simp⟩

def angle (a : ℝ) (i : Ix) (u : ℝ) :=
  if i=0 then Real.cos u - Real.cos a else Real.sin u
def factor (s u : ℝ) := if s=1 then 1 else Real.sin u
def mode (A : E ≃L[ℝ] E) (a s : ℝ) (p : Multi) (x : E) :=
  factor s (A x 0) * ∏ i, angle a i (A x i) ^ p i

theorem angle_trig (A : E ≃L[ℝ] E) (a : ℝ) (i : Ix) :
    FiniteTrig (periods A) (fun x => angle a i (A x i)) := by
  change FiniteTrig _ (fun x => angle a i (channel A i x))
  by_cases d : i=0
  · simpa [angle,d,sub_eq_add_neg] using
      (FiniteTrig.wave (channels A i) 0).add (FiniteTrig.const (-Real.cos a))
  simpa [angle,d] using FiniteTrig.sin (channels A i)

theorem mode_trig (A : E ≃L[ℝ] E) (a s : ℝ) (p : Multi) :
    FiniteTrig (periods A) (mode A a s p) := by
  have q : FiniteTrig (periods A) (fun x => factor s (A x 0)) := by
    by_cases d : s=1
    · simpa [factor,d] using FiniteTrig.const (S:=periods A) 1
    change FiniteTrig _ (fun x => factor s (channel A 0 x))
    simpa only [factor,d,ite_false] using FiniteTrig.sin (channels A 0)
  exact q.mul (FiniteTrig.prod (u:=fun i x => angle a i (A x i) ^ p i)
    (fun i => (angle_trig A a i).pow (p i)) Finset.univ)

end Ricci5.Outer
