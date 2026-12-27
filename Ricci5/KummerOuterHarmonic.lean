import Ricci5.KummerOuterTruncation

/-! # Finite trigonometric algebra on the physical translation lattice -/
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

def Frequency (S : Set E) (L : E →L[ℝ] ℝ) := ∀ y ∈ S, ∃ k : ℤ, L y = k * (2*Real.pi)

theorem Frequency.add {R : E →L[ℝ] ℝ} (p : Frequency S L) (q : Frequency S R) :
    Frequency S (L+R) := by
  intro y h
  obtain ⟨k,r⟩ := p _ h
  obtain ⟨l,u⟩ := q _ h
  exact ⟨k+l,by simp [r,u,add_mul]⟩

theorem Frequency.sub {R : E →L[ℝ] ℝ} (p : Frequency S L) (q : Frequency S R) :
    Frequency S (L-R) := by
  intro y h
  obtain ⟨k,r⟩ := p _ h
  obtain ⟨l,u⟩ := q _ h
  exact ⟨k-l,by simp [r,u,sub_mul]⟩

inductive FiniteTrig (S : Set E) : (E → ℝ) → Prop
  | wave {L : E →L[ℝ] ℝ} (h : Frequency S L) (a : ℝ) : FiniteTrig S fun x => Real.cos (L x + a)
  | add {f g : E → ℝ} (p : FiniteTrig S f) (q : FiniteTrig S g) : FiniteTrig S fun x => f x + g x
  | scale {f : E → ℝ} (a : ℝ) (p : FiniteTrig S f) : FiniteTrig S fun x => a * f x

namespace FiniteTrig

theorem const (a : ℝ) : FiniteTrig S (fun _ => a) := by
  have p : Frequency S 0 := fun _ _ => ⟨0,by simp⟩
  simpa using scale a (wave p 0)

theorem sin (h : Frequency S L) : FiniteTrig S (fun x => Real.sin (L x)) := by
  simpa only [← sub_eq_add_neg,Real.cos_sub_pi_div_two] using wave h (-(Real.pi/2))

theorem mul (p : FiniteTrig S f) (q : FiniteTrig S g) :
    FiniteTrig S fun x => f x * g x := by
  induction p with
  | @wave L h a =>
    induction q with
    | @wave R k b =>
      convert scale (1/2) ((wave (h.sub k) (a-b)).add (wave (h.add k) (a+b))) using 1
      funext x
      simp only [sub_apply,add_apply]
      rw [show L x - R x + (a-b) = L x + a - (R x+b) by ring,
        show L x + R x + (a+b) = L x + a + (R x+b) by ring,← Real.two_mul_cos_mul_cos]
      ring
    | add _ _ i j => simpa only [mul_add] using i.add j
    | scale c _ i => simpa only [mul_left_comm c] using scale c i
  | add _ _ i j => simpa only [add_mul] using i.add j
  | scale c _ i => simpa only [mul_assoc] using scale c i

theorem pow (p : FiniteTrig S f) (n : ℕ) : FiniteTrig S fun x => f x ^ n := by
  induction n with
  | zero => simpa using (const (S:=S) 1)
  | succ n i => simpa only [pow_succ] using i.mul p

theorem prod {I : Type*} {u : I → E → ℝ} (p : ∀ i, FiniteTrig S (u i)) (d : Finset I) :
    FiniteTrig S fun x => ∏ i ∈ d, u i x := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using (const (S:=S) 1)
  | insert i d j h => simpa only [Finset.prod_insert j] using (p i).mul h
end FiniteTrig

end Ricci5.Outer
