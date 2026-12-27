import Ricci5.KummerParametrixCoupling

/-! # Weighted inversion for a sum of local and nonlocal terms -/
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

namespace Coupling

variable (h : Coupling T α δ B C R) (c : C*roughCost B α ≤ 1/2)

def step (B : ℝ) (R : (I → Tower) → I → Field) (f g : I → Field) :=
  f + R (response B g)

include h in
theorem first (s : Source T α M f) : Graded T α δ M (step B R f 0) := by
  have x := (h.maps (h.interval.solve (Graded.zero (I:=I) T δ h.interval.frac))).full
  simp only [mul_zero] at x
  rw [step,x.eq_zero,add_zero]
  exact s.graded h.interval.pos h.interval.start

include h c

theorem decrease (x : Graded T α δ M g) (y : Graded T α δ N l) (d : Graded T α δ K (g-l)) :
    Graded T α δ (K/2) (step B R f g - step B R f l) := by
  rw [step,step,add_sub_add_left_eq_sub,h.diff (h.interval.solve x) (h.interval.solve y)]
  apply (h.maps (h.interval.difference x y d)).mono
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right c d.nn).trans_eq (by ring)

theorem solve (s : Source T α M f) :
    ∃ U, Control T α (gain δ T*(2*roughCost B α)*M) U ∧ Satisfies T R f U := by
  obtain ⟨g,b,x⟩ := Graded.fixed h.interval.frac (h.first s)
    (fun _ _ _ i j k => h.decrease c i j k)
  refine ⟨response B g,?_,fun i z _ => ?_⟩
  · rw [show gain δ T*(2*roughCost B α)*M = gain δ T*(roughCost B α*(2*M)) by ring]
    exact (h.interval.solve b).2 T (right_mem_Icc.mpr h.interval.start)
  have r := congrFun (congrFun x i) z
  rw [step,Pi.add_apply,Pi.add_apply] at r
  rw [response,rough_P]
  exact r.symm

theorem halve (p : Prefix T α δ M P₁)
    (e : ∀ i, EqOn (P (P₁ i)) (R P₁ i) (slab T)) :
    Prefix T α δ (M/2) P₁ := by
  have y := p.2 T (right_mem_Icc.mpr h.interval.start)
  have v (i : I) : Heat T (P₁ i) (R P₁ i) :=
    ⟨⟨(y.par i).jets,y.start i,e i⟩,par_continuous (y.par i) le_rfl,
      _,(y.par i).estimates.sup [] (by simp)⟩
  apply (h.interval.of_heat v (h.maps p)).mono
  rw [←mul_assoc,mul_comm _ C]
  exact (mul_le_mul_of_nonneg_right c p.1).trans_eq (by ring)

theorem unique (u : Control T α M P₁) (v : Control T α N P₂)
    (x : Satisfies T R f P₁) (y : Satisfies T R f P₂) :
    ∀ i w, degree w ≤ 2 → EqOn (P₁ i w) (P₂ i w) (slab T) := by
  have e (i) : EqOn (P ((P₁-P₂) i)) (R (P₁-P₂) i) (slab T) := by
    intro z k
    rw [Pi.sub_apply,P_sub,Pi.sub_apply,x _ _ k,y _ _ k,
      ←h.diff (u.toPrefix h.interval.pos) (v.toPrefix h.interval.pos),
      Pi.sub_apply,Pi.sub_apply,add_sub_add_left_eq_sub]
  have m (n) : Prefix T α δ (scale (M+N) n) (P₁-P₂) := by
    induction n with
    | zero => simpa only [scale_zero] using (u.sub v).toPrefix h.interval.pos
    | succ n ih => rw [scale_succ]; exact h.halve c ih e
  intro i w l z k
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have t := (scale_lim (M+N)).const_mul (gain δ T)
  rw [mul_zero] at t
  exact le_of_tendsto_of_tendsto tendsto_const_nhds t (Eventually.of_forall fun n =>
    (((m n).2 T (right_mem_Icc.mpr h.interval.start)).par i).estimates.sup w l z k)

end Coupling

def Solvable (T α : ℝ) (R : (I → Tower) → I → Field) :=
  ∃ D : ℝ, 0 < D ∧ ∀ {M : ℝ} {f : I → Field}, Source T α M f →
    ∃ U, Control T α (D*M) U ∧ Satisfies T R f U ∧
      ∀ {N V}, Control T α N V → Satisfies T R f V →
        ∀ i w, degree w ≤ 2 → EqOn (V i w) (U i w) (slab T)

theorem Coupling.solvable (h : Coupling T α δ B C R) (c : C*roughCost B α ≤ 1/2) :
    Solvable T α R := by
  refine ⟨gain δ T*(2*roughCost B α),mul_pos (gain_pos _ _) (mul_pos (by norm_num)
    h.interval.positive),fun {_ _} b => ?_⟩
  obtain ⟨U,u,e⟩ := h.solve c b
  exact ⟨U,u,e,fun {_ _} v w => h.unique c v u w e⟩

end Ricci5.Parametrix
