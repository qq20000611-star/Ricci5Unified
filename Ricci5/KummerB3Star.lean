import Ricci5.KummerB3Cup

/-! # Recovering the self-dual plane from the projected equation -/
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


theorem Cup.eq_class (q : Cup P L) {x y z : H} (t : L z ∈ Pᗮ) (r : x-y ∈ P) :
    ⟪L x,z⟫ = ⟪L y,z⟫ := by
  rw [q.symmetric,real_inner_comm,against_class t r,real_inner_comm,q.symmetric]

theorem Cup.closed (q : Cup P L) {x y : H} (t : L y ∈ Pᗮ) (r : x-y ∈ P) :
    L x ∈ Pᗮ := by
  have b := q.exact _ r
  rw [map_sub] at b
  exact (Pᗮ.sub_mem_iff_left t).mp b

theorem Cup.definite (q : Cup P L) (d : Density L G) (h : Elliptic G)
    (x : H) (r : 0 ≤ ⟪L (x-L (G x)),x-L (G x)⟫) : G x = L x := by
  let y := x-L (G x)
  have eq : L y = -(G y) := by
    simp only [y,map_sub,q.involution,d.preserve,neg_sub]
  change 0 ≤ ⟪L y,y⟫ at r
  rw [eq,inner_neg_left] at r
  have t : y = 0 := norm_eq_zero.mp (by nlinarith [h y])
  have z := congrArg L (sub_eq_zero.mp t)
  rwa [q.involution,eq_comm] at z

/-- The finite graph and its harmonic representatives with the literal
self-duality condition. No graph normalization identities are assumed. -/
structure Plane (P : Submodule ℝ H) (L G : End H) (e : I → H) (k : J → H)
    (u : Matrix I J ℝ) (A : I → H) : Prop where
  harmonic : ∀ i, represents P G (row e k u i) (A i)
  star : ∀ i, G (A i) = L (A i)

omit [Fintype I] in
theorem Side.duality (s : Side P L e k) (d : Density L G) (h : Elliptic G)
    (r : ∀ i, represents P G (row e k u i) (A i))
    (t : ∀ i j, ⟪G (A i),k j⟫ = u i j) : Plane P L G e k u A := by
  refine ⟨r,fun i => s.cup.definite d h _ (s.maximal _ ?_ ?_)⟩
  · rw [map_sub,s.cup.involution]
    exact Pᗮ.sub_mem (s.cup.closed (s.closed u i) (r i).1) (r i).2
  · intro j
    rw [map_sub,s.cup.involution,inner_sub_left,s.cup.eq_class (s.closedK j) (r i).1,
      s.second,t,sub_self]

omit [Fintype I] in
theorem Plane.half (z : Plane P L G e k u A) (s : Side P L e k) :
    Half P e k G u A := by
  refine ⟨z.harmonic,?_,?_⟩
  · intro i l
    rw [z.star,s.cup.eq_class (s.closedE l) (z.harmonic i).1,s.first]
  · intro i j
    rw [z.star,s.cup.eq_class (s.closedK j) (z.harmonic i).1,s.second]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Plane.orthogonal {v : Matrix J I ℝ} [Fintype I] (q : Cup P L)
    (d : Density L G) (a : Plane P L G e k u A) (b : Plane P (-L) G k e v B) (i j) :
    ⟪G (A i),B j⟫ = 0 := by
  have z := d.symmetric (A i) (B j)
  rw [a.star,b.star,_root_.neg_apply,inner_neg_right,← q.symmetric] at z
  rw [a.star]
  linarith

theorem Signature.transpose {v : Matrix J I ℝ} (s : Signature P L e k)
    (d : Density L G) (a : Plane P L G e k u A) (b : Plane P (-L) G k e v B) : v = uᵀ := by
  ext j i
  have r := (a.half s.positive).cross (v:=vᵀ) (b.half s.negative) i j
  rw [Plane.orthogonal s.positive.cup d a b] at r
  exact (sub_eq_zero.mp r.symm).symm

end Ricci5.Kummer.Projection.Graph

