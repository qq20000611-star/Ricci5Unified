import Ricci5.KummerOuterContactHeat

/-! # Uniqueness on the whole periodic cover with inverse-distance growth along all its axes -/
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

theorem Heated.sub (u : Heated F z) (v : Heated G z) : Heated (F-G) z := by
  obtain ⟨a,j,h⟩ := u
  obtain ⟨b,k,e⟩ := v
  exact ⟨fun i => a i - b i,fun i => (j i).sub (k i),
    by rw [Finset.sum_sub_distrib]; exact h.sub e⟩

theorem Heated.neg (u : Heated F z) : Heated (-F) z := by
  obtain ⟨a,j,h⟩ := u
  refine ⟨fun i => -a i,fun i => ?_,?_⟩
  · simpa only [neg_one_mul] using! (j i).mul (-1)
  rw [Finset.sum_neg_distrib]
  exact h.neg

theorem Wave.heated {S : Set E} (p : Wave S F) (z : Y) : Heated F z := by
  refine ⟨fun i => pd (some i) (pd (some i) F) z,?_,?_⟩
  · intro i
    exact ⟨_,Eventually.of_forall (((along_pd p.smooth (some i)).spatial z.1).slide z.2),
      ((along_pd (smooth_pd p.smooth (some i)) (some i)).spatial z.1) z.2⟩
  rw [← p.heat z]
  exact (along_pd p.smooth none).temporal z.2 z.1

def Interior (B : Cover) (T : ℝ) (F : Field) :=
  ∀ z ∈ slab T, 0 < z.1 → 0 < B.radius.ρ z.2 → Heated F z

theorem Border.nonpositive (h : Border B T M F) (u : Interior B T F)
    (j : y ∈ slab T) (a : 0 < B.radius.ρ y.2) : F y ≤ 0 := by
  by_contra! g
  obtain ⟨z,k,r⟩ := h.contact j a g
  exact r.impossible (u _ r.top r.time r.away)

theorem Border.neg (h : Border B T M F) : Border B T M (-F) :=
  ⟨fun v j z l => congrArg Neg.neg (h.periodic _ j _ l),
    fun z l => by simpa using! h.bound z l,fun z l p => (h.continuous z l p).neg,
    fun x p => by simp [h.initial _ p]⟩

theorem periodic_unique (h : Border B T M F) (u : Interior B T F)
    (j : y ∈ slab T) (a : 0 < B.radius.ρ y.2) : F y = 0 := by
  exact le_antisymm (h.nonpositive u j a) (neg_nonpos.mp
    (h.neg.nonpositive (fun z l k p => (u z l k p).neg) j a))

end Ricci5.Outer
