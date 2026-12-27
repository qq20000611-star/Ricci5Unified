import Ricci5.KummerParametrixPrefix

/-! # A time-delayed bound that uses no artificial intermediate initial data -/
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

namespace Prefix
variable (r : Range T α δ B) (v : Prefix T α δ M P₁) (m : t ∈ Icc 0 T)
include r v m

theorem earlier (i : I) (l : degree w ≤ 2) (k : w ≠ dt) (h : z ∈ slab t) :
    ∃ y ∈ slab t, Near y z δ ∧ z.2 = y.2 ∧
      |P₁ i w y| ≤ gain δ t*M*δ := by
  have q := v.2 t m
  have d := r.pos
  rcases le_total z.1 (δ^2) with e|e
  · refine ⟨(0,z.2),⟨le_rfl,m.1⟩,⟨by simpa using d.le,?_⟩,rfl,?_⟩
    · simpa only [sub_zero,abs_of_nonneg h.1] using e
    rw [spatial_zero (q.par i).jets m.1 (q.start i) l k,abs_zero]
    exact mul_nonneg q.nn d.le
  let s := z.1-δ^2
  have p : s ∈ Icc 0 t := ⟨sub_nonneg.mpr e,
    (sub_le_self _ (sq_nonneg _)).trans h.2⟩
  refine ⟨(s,z.2),p,⟨by simpa using d.le,?_⟩,rfl,?_⟩
  · change |z.1-s| ≤ δ^2
    rw [show z.1-s=δ^2 by unfold s; ring,abs_of_nonneg (sq_nonneg _)]
  have a := v.2 s ⟨p.1,p.2.trans m.2⟩
  have j : gain δ s ≤ gain δ t * δ := by
    apply le_trans _ (gain_delay d t)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sub_le_sub h.2 le_rfl) (by positivity))
  exact ((a.par i).estimates.sup w l (s,z.2) ⟨p.1,le_rfl⟩).trans
    ((mul_le_mul_of_nonneg_right j v.1).trans_eq (by ring))

theorem bound (i : I) (l : degree w ≤ 2) (k : w ≠ dt) :
    Bdd (slab t) (P₁ i w) (2*(gain δ t*M)*size δ α w) := by
  intro z h
  obtain ⟨y,p,u,a,b⟩ := earlier r v m i l k h
  have q := v.2 t m
  have j : |P₁ i w z - P₁ i w y| ≤ gain δ t*M*size δ α w := by
    rcases l.eq_or_lt with g|g
    · rw [size,ite_eq_left g]
      exact (q.par i).estimates.top _ g p h r.pos u
    rw [size,ite_eq_right g.ne]
    exact low_time (q.par i) r.frac q.nn (by omega) p h ⟨r.pos,r.one⟩ u a
  have f : δ ≤ size δ α w := by
    unfold size
    split
    · exact (Real.rpow_one δ).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge r.pos r.one r.frac.lt.le)
    exact le_rfl
  have a := b.trans (mul_le_mul_of_nonneg_left f q.nn)
  linarith only [a,j,abs_sub_abs_le_abs_sub (P₁ i w z) (P₁ i w y)]

theorem oscillation (i : I) (l : degree w ≤ 2) (k : w ≠ dt) :
    Osc (slab t) (P₁ i w) α (gain δ t*M*seminorm δ α w) := by
  have q := v.2 t m
  rcases l.eq_or_lt with g|g
  · rw [seminorm,ite_eq_left g,mul_one]
    exact (q.par i).estimates.top _ g
  rw [seminorm,ite_eq_right g.ne]
  intro z x y p s b n
  have d := r.pos
  have e := q.nn
  have u := r.frac.pos
  rcases le_total s δ with a|a
  · apply (low_near (q.par i) r.frac e (by omega) x p ⟨b,a.trans r.one⟩ n).trans
    calc
      _ = gain δ t*M*(6*s^(1-α))*s^α := by
        rw [mul_assoc (gain δ t*M),mul_assoc 6,←Real.rpow_add b,sub_add_cancel,Real.rpow_one]
        ring
      _ ≤ _ := by have := r.frac.lt; gcongr
  have c := bound r v m i l k
  rw [size,ite_eq_right g.ne] at c
  refine (abs_sub _ _).trans ((add_le_add (c y p) (c z x)).trans ?_)
  calc
    _ ≤ gain δ t*M*(6*δ^(1-α))*δ^α := by
      rw [mul_assoc (gain δ t*M),mul_assoc 6,←Real.rpow_add d,sub_add_cancel,Real.rpow_one]
      nlinarith
    _ ≤ _ := by gcongr

end Prefix

end Ricci5.Parametrix
