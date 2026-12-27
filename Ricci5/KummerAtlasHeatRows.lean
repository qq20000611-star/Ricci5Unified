import Ricci5.KummerAtlasHeatReady

/-! # Individual diagonal principal perturbations and arbitrary finite lower order couplings -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} [Finite I]
  {J : Type*} [Fintype J] {R : (I → Tower) → I → Field}
  {A : I → Ix → Ix → Field} {f : I → Field}

def drift (T : ℝ) (b : I → J → Field) (g : I → J → E → E)
    (m : I → J → I) (o : I → J → Dir) (U : I → Tower) :=
  localize T fun i z => ∑ j, b i j z * U (m i j) (trunc (o i j)) (change (g i j) z)

theorem lower_drift (k : Fraction α) {b : I → J → Field} {g : I → J → E → E}
    (q : ∀ i j, Ready T α (b i j) (g i j))
    (m : I → J → I) (o : I → J → Dir) :
    Lower T α (drift (T:=T) b g m o) := by
  choose a d e w using fun i j => (q i j).entry k (m i j) (o i j)
  have r : drift (T:=T) b g m o = matrix a := by
    funext U i z
    apply congrArg (fun H => localize T H i z)
    funext j y
    simp only [Parametrix.run,w]
  rw [r]
  exact lower_matrix k e d

def allowance (B α : ℝ) := 1/(200*roughCost B α)

theorem allow_pos (k : Fraction α) (b : 0 < B) : 0 < allowance B α := by
  have := zero_lt_one.trans_le (roughCost_one b k)
  unfold allowance
  positivity

def Frozen (T α B : ℝ) (A : I → Ix → Ix → Field) :=
  ∀ i j l, Good T α (A i j l) ∧ Bdd (slab T) (A i j l) (allowance B α)

def mainRow (A : I → Ix → Ix → Field) (U : I → Tower) (i : I) (z : Y) :=
  ∑ j, ∑ l, A i j l z * U i [some j,some l] z

omit [Finite I] in
theorem Frozen.entry (q : Frozen T α B A) (k : Fraction α) (p : 0 < B)
    (i : I) (jl : Ix × Ix) :
    ∃ a : Term I T α, a.principal = allowance B α ∧ a.timeless ∧
      ∀ U z, a.apply U z = A i jl.1 jl.2 z * U i [some jl.1,some jl.2] z := by
  obtain ⟨_,n,_,h⟩ := Ready.bounded (q i jl.1 jl.2).1 k
  refine ⟨⟨i,[some jl.1,some jl.2],by simp [cost],by simp [dt],A i jl.1 jl.2,id,
      _,_,1,(q i jl.1 jl.2).2,h,Transport.self _ _,(allow_pos k p).le,n⟩,
    ?_,⟨fun _ => rfl,le_rfl⟩,fun _ _ => rfl⟩
  simp [Term.principal,cost]

theorem Frozen.inverse (q : Frozen T α B A) (k : Fraction α) (t : 0 ≤ T)
    (d : 0 < B) (s : T ≤ B^2) (l : Lower T α R) :
    Solvable T α ((fun U => localize T (mainRow A U)) + R) := by
  choose a c h e using q.entry k d
  have u : (fun U => localize T (mainRow A U)) = matrix a := by
    funext U i z
    apply congrArg (fun H => localize T H i z)
    funext j y
    simp only [mainRow,Parametrix.run,e,Fintype.sum_prod_type]
  rw [u]
  apply nonlocal_system k t d s h _ l
  intro i
  simp only [c,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  have := zero_lt_one.trans_le (roughCost_one d k)
  unfold allowance
  norm_num [Ix]
  field_simp
  norm_num

end Ricci5.AtlasHeat
