import Ricci5.KummerB3Star

/-! # Existence and uniqueness of the two graphs -/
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


omit [Fintype I] in
theorem Side.exists_plane [CompleteSpace H] [P.HasOrthogonalProjection]
    (s : Side P L e k) (d : Density L G) (h : Elliptic G) :
    ∃ u A, Plane P L G e k u A := by
  let R := L.comp (G.comp L)
  have inv (y : H) : G (R y) = y := (d.preserve (L y)).trans (s.cup.involution y)
  have a : Elliptic R := s.cup.elliptic h
  choose Y hY ht using fun i => modulo P (a.penalized k) (e i)
  let u : Matrix I J ℝ := Matrix.of fun i j => ⟪Y i,k j⟫
  let A := fun i => R (Y i)
  refine ⟨u,A,s.duality d h (fun i => ⟨?_,?_⟩) (fun i j => ?_)⟩
  · have v := ht i
    rw [penalty] at v
    rw [row,sub_sub_eq_add_sub]
    exact v
  · exact (show G (A i) = Y i from inv _).symm ▸ hY i
  · rw [show G (A i) = Y i from inv _]; rfl

structure Split (P : Submodule ℝ H) (L G : End H) (e : I → H) (k : J → H)
    (u : Matrix I J ℝ) (A : I → H) (B : J → H) : Prop where
  positive : Plane P L G e k u A
  negative : Plane P (-L) G k e uᵀ B

theorem Split.frame (s : Signature P L e k) (d : Density L G) (b : Split P L G e k u A B) :
    Frame P e k G u A B :=
  ⟨d.symmetric,b.positive.half s.positive,b.negative.half s.negative⟩

theorem Signature.exists_split [CompleteSpace H] [P.HasOrthogonalProjection]
    (s : Signature P L e k) (d : Density L G) (h : Elliptic G) :
    ∃ u A B, Split P L G e k u A B := by
  obtain ⟨v,C,a⟩ := s.positive.exists_plane d h
  obtain ⟨w,D,b⟩ := s.negative.exists_plane d.neg h
  rw [s.transpose d a b] at b
  exact ⟨v,C,D,a,b⟩

omit [Fintype I] [DecidableEq J] in
theorem Half.unique {v : Matrix I J ℝ} {C : I → H}
    (a : Half P e k G u A) (b : Half P e k G v C) (h : Elliptic G) :
    u = v ∧ A = C := by
  have e : A = C := by
    funext i
    have z := a.lipschitz b h i
    rw [sub_self,norm_zero,mul_zero,zero_mul] at z
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm z (norm_nonneg _)))
  refine ⟨?_,e⟩
  ext i j
  rw [← a.other,← b.other,e]

theorem Frame.unique {v : Matrix I J ℝ} {C : I → H} {D : J → H}
    (a : Frame P e k G u A B) (b : Frame P e k G v C D) (h : Elliptic G) :
    u = v ∧ A = C ∧ B = D :=
  ⟨(a.plus.unique b.plus h).1,(a.plus.unique b.plus h).2,(a.minus.unique b.minus h).2⟩

end Ricci5.Kummer.Projection.Graph

