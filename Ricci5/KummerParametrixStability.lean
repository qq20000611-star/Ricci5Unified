import Ricci5.KummerParametrixPerturbed

/-! # A priori classical uniqueness for arbitrary bounded finite-norm solutions -/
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

theorem Control.sub (p : Control T α M P₁) (q : Control T α N P₂) :
    Control T α (M+N) (P₁-P₂) :=
  ⟨add_nonneg p.nn q.nn,fun i x => by simp [p.start i x,q.start i x],
    fun i => ⟨(p.par i).jets.sub (q.par i).jets,
      whole_sub (p.par i).estimates (q.par i).estimates⟩⟩

theorem Control.refine (p : Control T α M P₁) (h : Window T α δ)
    (a : Source T α N f) (e : ∀ i, EqOn (P (P₁ i)) (f i) (slab T)) :
    Control T α (cost₂ α*N) P₁ := by
  refine ⟨mul_nonneg (zero_le_one.trans h.cost) a.nn,p.start,fun i => ?_⟩
  have v := p.par i
  have q : Heat T (P₁ i) (f i) :=
    ⟨⟨v.jets,p.start i,e i⟩,par_continuous v le_rfl,_,v.estimates.sup [] (by simp)⟩
  exact q.estimate (a.valid i) h.close

theorem Small.improve (h : Small T α M C R) (x : Window T α δ) (s : C*cost₂ α ≤ 1/2)
    (a : Source T α N f) (v : Control T α K P₁) (l : K ≤ M)
    (e : ∀ i, EqOn (P (P₁ i)) ((f+R P₁) i) (slab T)) :
    Control T α (cost₂ α*N + K/2) P₁ := by
  have q := v.refine x (a.add (h.maps v l)) e
  apply q.mono
  rw [mul_add,←mul_assoc (cost₂ α) C,mul_comm (cost₂ α) C]
  nlinarith [v.nn]

theorem Small.unique (h : Small T α M C R) (x : Window T α δ) (s : C*cost₂ α ≤ 1/2)
    (a : Control T α M P₁) (b : Control T α M P₂)
    (e₁ : ∀ i, EqOn (P (P₁ i)) ((f+R P₁) i) (slab T))
    (e₂ : ∀ i, EqOn (P (P₂ i)) ((f+R P₂) i) (slab T)) :
    ∀ i w, degree w ≤ 2 → EqOn (P₁ i w) (P₂ i w) (slab T) := by
  have e (i) : EqOn (P ((P₁-P₂) i)) ((R P₁-R P₂) i) (slab T) := by
    intro z j
    rw [Pi.sub_apply,P_sub,Pi.sub_apply,e₁ i j,e₂ i j]
    simp
  have p (n) : Control T α (scale (M+M) n) (P₁-P₂) := by
    induction n with
    | zero => simpa using a.sub b
    | succ n u =>
      apply (u.refine x (h.lipschitz a b u) e).mono
      rw [scale_succ,←mul_assoc,mul_comm (cost₂ α) C]
      nlinarith [u.nn]
  intro i w k z g
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (scale_lim (M+M))
    (Eventually.of_forall fun n => ((p n).par i).estimates.sup w k z g)

end Ricci5.Parametrix
