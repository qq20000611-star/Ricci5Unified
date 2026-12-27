import Ricci5.KummerOuterPulse

/-! # Uniqueness of the exterior response to an early control, allowing a pole -/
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

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

open A6.Time
variable {S : Set E} {l : ℝ}

theorem Border.sub (p : Border B T M F) (q : Border B T C G) :
    Border B T (M+C) (F-G) where
  periodic := p.periodic.sub q.periodic
  bound := by
    intro z h
    exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (B.radius.nn z.2)).trans
      (by rw [add_mul]; exact add_le_add (p.bound z h) (q.bound z h))
  continuous := fun z h u => (p.continuous z h u).sub (q.continuous z h u)
  initial := fun x h => by rw [Pi.sub_apply,p.initial _ h,q.initial _ h,sub_zero]

theorem Wave.border (h : Wave S G) (p : (B.Λ : Set E) ⊆ S) (e : Ramp 0 T l r) :
    ∃ M, Border B T M (ramped l r G) := by
  let U := ramped l r G
  have a : Periodic B T U := by
    intro v k z _
    simp only [U,ramped,h.period _ (p k) z]
  have b : Continuous U := (ramped_smooth h.smooth l r).continuous
  have d : Periodic B T (fun z => |U z| * B.radius.ρ z.2) := by
    intro v k z g
    simp only [a _ k _ g,B.periodic k]
  obtain ⟨z,_,q⟩ := d.maximum (e.lo.trans (e.gap.trans e.hi)).le
    ((b.abs.mul (B.radius.cont.comp continuous_snd)).continuousOn)
  exact ⟨_,a,fun _ k => q _ k,fun _ _ _ => b.continuousWithinAt,
    fun x _ => by simp only [ramped,e.first e.lo.le,zero_mul]⟩

def ForcedOn (B : Cover) (T : ℝ) (F G : Field) :=
  ∀ z ∈ slab T, 0 < z.1 → 0 < B.radius.ρ z.2 → Forced F G z

theorem response (b : Border B T M F) (h : Wave S G) (p : (B.Λ : Set E) ⊆ S)
    (e : Ramp 0 T l r) (f : ForcedOn B T F (pulse l r G))
    (u : z ∈ slab T) (d : 0 < B.radius.ρ z.2) : F z = ramped l r G z := by
  obtain ⟨_,w⟩ := h.border p e
  exact sub_eq_zero.mp (periodic_unique (b.sub w)
    (fun y j v k => (f y j v k).sub (h.pulse l r y)) u d)

end Ricci5.Outer
