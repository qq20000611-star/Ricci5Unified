import Ricci5.KummerParametrixGlobal

/-! # Uniqueness on arbitrary horizons and a common linear estimate -/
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

variable {J : Type*} [Fintype J] {a : I → J → Term I T α}

theorem Control.toPrefix (q : Control T α M P₁) (d : 0 < δ) : Prefix T α δ M P₁ := by
  refine ⟨q.nn,fun t h => ?_⟩
  apply Control.mono _ (le_mul_of_one_le_left q.nn (gain_one d h.1))
  exact ⟨q.nn,q.start,fun i => ⟨(q.par i).jets.restrict (Icc_subset_Icc_right h.2) le_rfl,
    (q.par i).estimates.restrict (fun _ l => ⟨l.1,l.2.trans h.2⟩)⟩⟩

theorem Prefix.mono (v : Prefix T α δ M P₁) (l : M ≤ N) :
    Prefix T α δ N P₁ :=
  ⟨v.1.trans l,fun _ h => (v.2 _ h).mono (mul_le_mul_of_nonneg_left l (gain_pos _ _).le)⟩

theorem Scheme.halve (q : Scheme a δ B C)
    (p : Prefix T α δ M P₁) (e : ∀ i, EqOn (P (P₁ i)) (matrix a P₁ i) (slab T)) :
    Prefix T α δ (M/2) P₁ := by
  have y := p.2 T (right_mem_Icc.mpr q.interval.start)
  have h (i : I) : Heat T (P₁ i) (matrix a P₁ i) :=
    ⟨⟨(y.par i).jets,y.start i,e i⟩,par_continuous (y.par i) le_rfl,
      _,(y.par i).estimates.sup [] (by simp)⟩
  apply (q.interval.of_heat h (graded_matrix q.interval p q.changes q.cost q.nn)).mono
  exact (show roughCost B α*(2*C*M)=2*C*roughCost B α*M by ring).trans_le
    ((mul_le_mul_of_nonneg_right q.contraction p.1).trans_eq (by ring))

theorem Scheme.unique (q : Scheme a δ B C)
    (u : Control T α M P₁) (v : Control T α N P₂)
    (x : Equation a f P₁) (y : Equation a f P₂) :
    ∀ i w, degree w ≤ 2 → EqOn (P₁ i w) (P₂ i w) (slab T) := by
  have h (i) : EqOn (P ((P₁-P₂) i)) (matrix a (P₁-P₂) i) (slab T) := by
    intro z k
    rw [Pi.sub_apply,P_sub,Pi.sub_apply,x _ _ k,y _ _ k,←matrix_sub,Pi.sub_apply,
      Pi.sub_apply,matrix,matrix,localize,localize,ext_eq _ k,ext_eq _ k,add_sub_add_left_eq_sub]
    rfl
  have m (n) : Prefix T α δ (scale (M+N) n) (P₁-P₂) := by
    induction n with
    | zero => simpa only [scale_zero] using (u.sub v).toPrefix q.interval.pos
    | succ n ih => rw [scale_succ]; exact q.halve ih h
  intro i w l z k
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have t := (scale_lim (M+N)).const_mul (gain δ T)
  rw [mul_zero] at t
  exact le_of_tendsto_of_tendsto tendsto_const_nhds t (Eventually.of_forall fun n =>
    (((m n).2 T (right_mem_Icc.mpr q.interval.start)).par i).estimates.sup w l z k)

theorem scheme [Finite I] (k : Fraction α) (t : 0 ≤ T) (d : 0 < B)
    (s : T ≤ B^2) (h : Timeless a)
    (l : ∀ i, ∑ j, (a i j).principal < 1/(4*roughCost B α)) :
    ∃ δ C, Scheme a δ B C := by
  have p : 0 < roughCost B α := zero_lt_one.trans_le (roughCost_one d k)
  obtain ⟨δ,i,m⟩ := duration k l
  exact ⟨δ,_,⟨k,t,d,s,i.1,i.2⟩,h,m,by positivity,by apply le_of_eq; field_simp; norm_num⟩

theorem system [Finite I] (k : Fraction α) (t : 0 ≤ T) (d : 0 < B)
    (s : T ≤ B^2) (h : Timeless a)
    (l : ∀ i, ∑ j, (a i j).principal < 1/(4*roughCost B α)) :
    ∃ D : ℝ, 0 < D ∧ ∀ {M : ℝ} {f : I → Field}, Source T α M f →
      ∃ U, Control T α (D*M) U ∧ Equation a f U ∧
      ∀ {N V}, Control T α N V → Equation a f V →
        ∀ i w, degree w ≤ 2 → EqOn (V i w) (U i w) (slab T) := by
  obtain ⟨δ,C,q⟩ := scheme k t d s h l
  refine ⟨gain δ T*(2*roughCost B α),mul_pos (gain_pos _ _) (mul_pos (by norm_num)
    q.interval.positive),fun {_ _} b => ?_⟩
  obtain ⟨U,u,e⟩ := q.solve b
  exact ⟨U,u,e,fun {_ _} v w => q.unique v u w e⟩

end Ricci5.Parametrix
