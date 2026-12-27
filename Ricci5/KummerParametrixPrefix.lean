import Ricci5.KummerParametrixWeightedIteration

/-! # Causality of the Euclidean heat estimates in graded norms -/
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

structure Range (T α δ B : ℝ) : Prop where
  frac : Fraction α
  start : 0 ≤ T
  horizon : 0 < B
  endtime : T ≤ B^2
  pos : 0 < δ
  one : δ ≤ 1

def response (B : ℝ) (f : I → Field) (i : I) := roughJet B (f i)
def Prefix (T α δ M : ℝ) (U : I → Tower) :=
  0 ≤ M ∧ ∀ t ∈ Icc 0 T, Control t α (gain δ t*M) U

theorem Heat.early (v : Heat T V F) (k : t ≤ T) :
    Heat t V (extend t F) := by
  have r : slab t ⊆ slab T := fun _ x => ⟨x.1,x.2.trans k⟩
  obtain ⟨_,p⟩ := v.bound
  exact ⟨⟨v.derivatives.restrict (Icc_subset_Icc_right k) le_rfl,v.initial,
    fun _ x => (v.equation (r x)).trans (ext_eq F x).symm⟩,v.cont.mono r,_,p.restrict r⟩

theorem Heat.control (u : Heat T V F) (h : 0 < B) (k : T ≤ B^2) (a : Rough T α M F) :
    Par T V 2 α (roughCost B α * M) := by
  have p := u.unique (Heat.rough a h k) (fun _ _ => rfl)
  have q := a.all_bounds h
  refine ⟨u.derivatives,fun w l z x => ?_,?_,?_⟩
  · rw [p w l x]; exact q.sup w l z x
  · intro w l z x y b r e g
    rw [p w l.le b,p w l.le x]; exact q.top w l x b e g
  intro w l z x y b r e g d
  have j : degree w ≤ 2 := by omega
  rw [p w j b,p w j x]; exact q.time w l x b e g d

namespace Range
variable (r : Range T α δ B)
include r

theorem positive : 0 < roughCost B α := zero_lt_one.trans_le (roughCost_one r.horizon r.frac)

theorem of_heat (v : ∀ i, Heat T (P₁ i) (f i)) (a : Graded T α δ M f) :
    Prefix T α δ (roughCost B α*M) P₁ := by
  have n := mul_nonneg r.positive.le a.nn
  refine ⟨n,fun t l => ⟨mul_nonneg (gain_pos _ _).le n,fun i => (v i).initial,fun i => ?_⟩⟩
  rw [mul_left_comm]
  exact ((v i).early l.2).control r.horizon (l.2.trans r.endtime) ((a.earlier _ l).valid i)

theorem solve (a : Graded T α δ M f) :
    Prefix T α δ (roughCost B α*M) (response B f) :=
  r.of_heat (fun i => Heat.rough (a.full.valid i) r.horizon r.endtime) a

theorem difference (a : Graded T α δ M f) (b : Graded T α δ N g)
    (c : Graded T α δ K (f-g)) :
    Prefix T α δ (roughCost B α*K) (response B f - response B g) :=
  r.of_heat (fun i => (Heat.rough (a.full.valid i) r.horizon r.endtime).sub
    (Heat.rough (b.full.valid i) r.horizon r.endtime)) c

end Range

end Ricci5.Parametrix
