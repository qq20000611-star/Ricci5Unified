import Ricci5.KummerB3Coercive

/-! # The fixed intersection pairing and the moving Hodge star

Here L is the star at the reference metric. The closed space is the
annihilator of exact forms for the cup pairing. A metric density G on
two-forms preserves this pairing; the moving star is L ∘ G. -/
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


structure Cup (P : Submodule ℝ H) (L : End H) : Prop where
  symmetric : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫
  involution : ∀ x, L (L x) = x
  exact : ∀ x ∈ P, L x ∈ Pᗮ

structure Density (L G : End H) : Prop where
  symmetric : ∀ x y, ⟪G x,y⟫ = ⟪x,G y⟫
  preserve : ∀ x, G (L (G x)) = L x

theorem Cup.neg (q : Cup P L) : Cup P (-L) := by
  constructor
  · intro x y
    rw [_root_.neg_apply,_root_.neg_apply,inner_neg_left,inner_neg_right,q.symmetric]
  · intro x
    simp only [_root_.neg_apply,map_neg,q.involution,neg_neg]
  · intro x hx
    exact Pᗮ.neg_mem (q.exact x hx)

theorem Density.neg (d : Density L G) : Density (-L) G := by
  refine ⟨d.symmetric,fun x => ?_⟩
  simp only [_root_.neg_apply,map_neg,d.preserve]

theorem Density.one (L : End H) : Density L 1 := ⟨fun _ _ => rfl,fun _ => rfl⟩

theorem Cup.elliptic (q : Cup P L) (h : Elliptic G) :
    Elliptic (L.comp (G.comp L)) := by
  intro y
  have t := h (L y)
  rw [← real_inner_self_eq_norm_sq,q.symmetric,q.involution,real_inner_self_eq_norm_sq] at t
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,q.symmetric]
  exact t

/-- Orthonormality for the indefinite pairing and maximality of the
negative block inside closed forms modulo exact forms. -/
structure Side (P : Submodule ℝ H) (L : End H) (e : I → H) (k : J → H) : Prop where
  cup : Cup P L
  closedE : ∀ i, L (e i) ∈ Pᗮ
  closedK : ∀ j, L (k j) ∈ Pᗮ
  pos : ∀ i l, ⟪L (e i),e l⟫ = if i=l then 1 else 0
  neg : ∀ j l, ⟪L (k j),k l⟫ = if j=l then -1 else 0
  cross : ∀ i j, ⟪L (e i),k j⟫ = 0
  maximal : ∀ x, L x ∈ Pᗮ → (∀ j, ⟪L x,k j⟫ = 0) → 0 ≤ ⟪L x,x⟫

structure Signature (P : Submodule ℝ H) (L : End H) (e : I → H) (k : J → H) : Prop where
  positive : Side P L e k
  negative : Side P (-L) k e

namespace Side
variable (s : Side P L e k)

include s

omit [Fintype I] in
theorem closed (u : Matrix I J ℝ) (i) : L (row e k u i) ∈ Pᗮ := by
  rw [row,map_sub,map_sum]
  refine Pᗮ.sub_mem (s.closedE i) (Pᗮ.sum_mem fun j _ => ?_)
  rw [map_smul]
  exact Pᗮ.smul_mem _ (s.closedK j)

omit [Fintype I] in
theorem first (u : Matrix I J ℝ) (i l) :
    ⟪L (row e k u i),e l⟫ = if i=l then 1 else 0 := by
  have t (j) : ⟪L (k j), e l⟫ = 0 := by rw [s.cup.symmetric,real_inner_comm,s.cross]
  simp only [row,map_sub,inner_sub_left,s.pos,map_sum,sum_inner,map_smul,real_inner_smul_left,t,
    mul_zero,Finset.sum_const_zero,sub_zero]

omit [Fintype I] in
theorem second (u : Matrix I J ℝ) (i j) : ⟪L (row e k u i),k j⟫ = u i j := by
  simp [row,map_sub,inner_sub_left,s.cross,map_sum,sum_inner,map_smul,real_inner_smul_left,s.neg,
    mul_ite]

end Side

end Ricci5.Kummer.Projection.Graph

