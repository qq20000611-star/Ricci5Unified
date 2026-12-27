import Ricci5.KummerB3RaiseBound
import Ricci5.KummerB3Integration

/-! # The local forcing density, after eliminating the linear core heat operator -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {u : Ω → Point} {Z : Ω → Test}

def pay (p : ScaleDomain Ω) (x) := p.allTerms x * p.Z x

theorem pay_eq (x) : pay p x / p.s x^2 = p.cost x := by
  unfold pay ScaleDomain.allTerms ScaleDomain.cost ScaleDomain.rem ScaleDomain.R
    ScaleDomain.W ScaleDomain.phase ScaleDomain.Z Scales.cost
  ring

open Entries
/-- An explicit bound in terms of the two zeroth-order constants only.
For five-dimensional component matrices this equals min 1 (1/(50*L*K)). -/
def allowance (L K : ℝ) := min 1 (threshold D L/K)

theorem allowance_pos {L K : ℝ} (l : 0 < L) (k : 0 < K) :
    0 < allowance L K := lt_min one_pos (div_pos (threshold_pos l) k)

/-- Smallness of the actual perturbation, used only for matrix inversion.
No estimate on the inverse of the perturbed metric is required. -/
structure SmallData (p : ScaleDomain Ω) (u : Ω → Point) : Prop where
  unit : ∀ x, p.H x ≤ 1
  matrix : Small (fun x => (u x).m) (fun x => (u x).h)

theorem SmallData.of_size {L K : ℝ} (l : 0 < L) (k : 0 < K)
    (ref : ∀ x, Size (u x).m.dual L)
    (pert : ∀ x, Size (u x).h.h (K*p.H x))
    (low : ∀ x, p.H x ≤ allowance L K) : SmallData p u := by
  refine ⟨fun x => (le_min_iff.mp (low x)).1, L,l,ref,fun x i j => ?_⟩
  exact (pert x i j).trans ((le_div_iff₀' k).mp (le_min_iff.mp (low x)).2)

namespace Data
variable (h : Data p u) (k : TestBound p Z)
include h k

theorem commutator : Est p 2 (pay p) (fun x => phaseError (u x) (Z x)) := by
  have w : MatEst p 0 p.W (fun x => vertical (u x).w.h) :=
    fun i j => h.core.value i.succ j.succ
  have v : MatEst p 1 p.W (fun x => vertical ((u x).w.d 0)) :=
    fun i j => h.core.first 0 i.succ j.succ
  have first (x) : p.W x*oneD p x ≤ pay p x := by
    rw [oneD,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.W_first x) (p.Z_nn _)
  have second (x) : p.W x*twoD p x ≤ pay p x := by
    rw [twoD,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.W_second x) (p.Z_nn _)
  have t := w.pair (k.Jt h.background) second
  have z := w.pair (k.Jz h.background) first
  have zz := w.pair (k.Jzz h.background) second
  have d := v.pair (k.Jz h.background) first
  exact (t.neg.add (h.background.c.left ((d.const_mul 2).add zz))).add
    (h.gauge.drift.left (z.raise (by decide)))

theorem forcing (e : ∀ i j, Est p 2 p.allTerms (fun x => (u x).error i j)) :
    Big p.z p.cost (fun x => forcingDensity (u x) (Z x)) := by
  have h₁ : MatEst p 2 p.allTerms (fun x => Matrix.of (u x).error) := e
  have h₂ := h₁.pair (k.J h.background) (c := pay p) (fun _ => le_rfl)
  exact (h₂.add (h.commutator k)).raw.mono fun x => (pay_eq x).le

omit k in
theorem constants :
    ∃ L ≥ 1, ∃ K ≥ 1, (∀ x, Size (u x).m.dual L) ∧
      (∀ x, Size (u x).h.h (K*p.H x)) ∧
      0 < allowance L K ∧ ((∀ x, p.H x ≤ allowance L K) → SmallData p u) := by
  obtain ⟨L,l,r⟩ := h.background.dual.uniform
  have h' : MatBig p.z p.H (fun x => (u x).h.h) := fun i j => (h.total.value i j).big
  obtain ⟨K,k',s⟩ := h'.uniform
  have hl := zero_lt_one.trans_le l
  have hk := zero_lt_one.trans_le k'
  have b (x) : Size (u x).m.dual L := fun i j => by simpa using (r i j).value x
  have c (x) : Size (u x).h.h (K*p.H x) := fun i j => (s i j).value x
  exact ⟨L,l,K,k',b,c,allowance_pos hl hk,SmallData.of_size hl hk b c⟩

theorem quantitative (low : SmallData p u) :
    Big p.z p.cost (fun x => forcingDensity (u x) (Z x)) :=
  h.forcing k (h.errors low.matrix low.unit)

theorem controlled :
    ∃ ε > 0, (∀ x, p.H x ≤ ε) → Big p.z p.cost (fun x => forcingDensity (u x) (Z x)) := by
  obtain ⟨a,hpos,f⟩ := h.threshold
  exact ⟨a,hpos,fun low => h.forcing k (f low)⟩

end Data
end Ricci5.Kummer.Projection.Tensor
