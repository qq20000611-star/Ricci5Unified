import Ricci5.KummerB3Cup

/-! # Recovering maximality from a signed basis of the quotient -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}
  {L G : End H} {u : Matrix I J ℝ} {A : I → H} {B : J → H}


/-- The e and k are a signed orthonormal basis of closed forms modulo
exact forms. The pairing on closed forms is the cup product. -/
structure Classes (P : Submodule ℝ H) (L : End H) (e : I → H) (k : J → H) : Prop where
  closedE : ∀ i, L (e i) ∈ Pᗮ
  closedK : ∀ j, L (k j) ∈ Pᗮ
  pos : ∀ i l, ⟪L (e i),e l⟫ = if i=l then 1 else 0
  neg : ∀ j l, ⟪L (k j),k l⟫ = if j=l then -1 else 0
  cross : ∀ i j, ⟪L (e i),k j⟫ = 0
  spans : ∀ x, L x ∈ Pᗮ → ∃ a : I → ℝ, ∃ b : J → ℝ,
    x - ((∑ i, a i • e i) + ∑ j, b j • k j) ∈ P

namespace Classes
variable (c : Classes P L e k) (q : Cup P L)
include c q

theorem swap : Classes P (-L) k e := by
  refine ⟨fun j => Pᗮ.neg_mem (c.closedK j),fun i => Pᗮ.neg_mem (c.closedE i),?_,?_,?_,?_⟩
  · intro i l
    rw [_root_.neg_apply,inner_neg_left,c.neg]
    split <;> simp
  · intro i l
    rw [_root_.neg_apply,inner_neg_left,c.pos]
    split <;> simp
  · intro j i
    rw [_root_.neg_apply,inner_neg_left,q.symmetric,real_inner_comm,c.cross,neg_zero]
  intro x h
  rw [_root_.neg_apply,neg_mem_iff] at h
  obtain ⟨a,b,r⟩ := c.spans x h
  exact ⟨b,a,by rwa [add_comm]⟩

theorem maximal (x : H) (hx : L x ∈ Pᗮ) (h : ∀ j, ⟪L x,k j⟫ = 0) :
    0 ≤ ⟪L x,x⟫ := by
  obtain ⟨a,b,r⟩ := c.spans x hx
  have t i : ⟪L x,e i⟫ = a i := by
    have z j : ⟪L (k j),e i⟫ = 0 := by rw [q.symmetric,real_inner_comm,c.cross]
    rw [q.symmetric,real_inner_comm,against_class (c.closedE i) r,real_inner_comm,← q.symmetric]
    simp [map_add,map_sum,map_smul,inner_add_left,sum_inner,real_inner_smul_left,z,c.pos]
  rw [against_class hx r,inner_add_right,inner_sum,inner_sum]
  simp only [real_inner_smul_right,t,h,mul_zero,Finset.sum_const_zero,add_zero]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem side : Side P L e k :=
  ⟨q,c.closedE,c.closedK,c.pos,c.neg,c.cross,c.maximal q⟩

theorem signature : Signature P L e k :=
  ⟨c.side q,(c.swap q).side q.neg⟩

end Classes

end Ricci5.Kummer.Projection.Graph

