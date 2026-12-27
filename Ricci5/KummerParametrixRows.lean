import Ricci5.KummerParametrixDelay

/-! # Uniform row bounds on every time prefix for same-time chart changes -/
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

namespace Term

theorem graded (b : Term I T α) (r : Range T α δ B)
    (v : Prefix T α δ M P₁) (m : t ∈ Icc 0 T) (h : b.timeless) :
    Bdd (slab t) (b.apply P₁) (2*b.price δ*(gain δ t*M)) ∧
      Osc (slab t) (b.apply P₁) α (2*b.price δ*(gain δ t*M)) := by
  have i : slab t ⊆ slab T := fun _ p => ⟨p.1,p.2.trans m.2⟩
  have e : Transport t b.L b.coeff b.change :=
    ⟨b.trans.pos,fun z j _ => by change (b.change z).1 ∈ Icc 0 t; rw [h.1]; exact j,
      fun _ x g _ y k _ d => b.trans.near (i x) g (i y) k d⟩
  have c := b.bound.restrict i
  have d := b.osc.restrict i
  have k := Prefix.bound r v m b.input b.order b.spatial
  have g := Prefix.oscillation r v m b.input b.order b.spatial
  have p := r.pos
  have l := b.trans.pos
  have n := b.size_nn
  have q := b.osc_nn
  have a := (v.2 t m).nn
  have u : 0 ≤ size δ α b.word := by unfold size; split <;> positivity
  have w : 0 ≤ seminorm δ α b.word := by unfold seminorm; split <;> positivity
  have P : 0 ≤ b.m * seminorm δ α b.word * b.L^α * (gain δ t*M) :=
    mul_nonneg (by positivity) a
  have Q : 0 ≤ b.d * size δ α b.word * (gain δ t*M) := mul_nonneg (by positivity) a
  have U : 0 ≤ b.m * size δ α b.word * (gain δ t*M) := mul_nonneg (by positivity) a
  constructor
  · apply (e.sup c k n (mul_nonneg (mul_nonneg (by norm_num) a) u)).mono
    unfold price
    linarith only [P,Q]
  apply (e.osc c d k g n (mul_nonneg a w)).mono
  unfold price
  linarith only [P,U]

end Term

def Timeless (a : I → J → Term I T α) := ∀ i j, (a i j).timeless

theorem run_bound (r : Range T α δ B) (v : Prefix T α δ M P₁) (m : t ∈ Icc 0 T)
    (e : Timeless a) (l : ∀ i, ∑ j, (a i j).price δ ≤ C) (k : 0 ≤ C) :
    Source t α (gain δ t*(2*C*M)) (localize t (run a P₁)) := by
  have p := gain_pos δ t
  have n := v.1
  have q := (v.2 t m).nn
  have w (i) : ∑ j, 2*(a i j).price δ*(gain δ t*M) ≤ gain δ t*(2*C*M) := by
    rw [←Finset.sum_mul,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (l i) (by norm_num : (0:ℝ) ≤ 2))
      q).trans_eq (by ring)
  have f : 0 ≤ gain δ t*(2*C*M) := by positivity
  refine ⟨f,fun i => extend_rough r.frac f ?_ ?_⟩
  · intro z x
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => ((a i j).graded r v m (e i j)).1 z x).trans (w i))
  intro z x y b s h u
  rw [run,run,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => ((a i j).graded r v m (e i j)).2 x b h u).trans
      (by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (w i) (by positivity)))

theorem graded_matrix (r : Range T α δ B) (v : Prefix T α δ M P₁)
    (e : Timeless a) (l : ∀ i, ∑ j, (a i j).price δ ≤ C) (k : 0 ≤ C) :
    Graded T α δ (2*C*M) (matrix a P₁) := by
  have n := v.1
  refine ⟨by positivity,run_bound r v (right_mem_Icc.mpr r.start) e l k,fun t m => ?_⟩
  have g : localize t (matrix a P₁) = localize t (run a P₁) := by
    funext i z
    by_cases q : z ∈ slab t
    · have w : z ∈ slab T := ⟨q.1,q.2.trans m.2⟩
      simp only [matrix,localize,ext_eq _ q,ext_eq _ w]
    simp only [localize,ext_out _ q]
  rw [g]
  exact run_bound r v m e l k

end Ricci5.Parametrix
