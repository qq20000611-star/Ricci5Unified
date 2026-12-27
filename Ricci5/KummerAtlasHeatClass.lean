import Ricci5.KummerAtlasHeatFirst

/-! # Second order parabolic regularity of the actual Euclidean heat response -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

theorem Tower.local_word (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M)
    (l : degree w ≤ 2) : Local T α (V w) z :=
  Local.of_bounds (h.estimates.sup w l) (all_osc k h n l) self_mem_nhdsWithin

theorem Tower.half (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M) :
    Half T α (V []) z := by
  refine ⟨_,self_mem_nhdsWithin,2*M,by positivity,
    (h.estimates.sup [] (by decide)).mono (by linarith),?_⟩
  intro x a y b r p t e
  rcases le_total r 1 with o|o
  · have q := temporal_estimate h a (show y.1 ∈ Icc 0 T from b)
    rw [←e,Prod.mk.eta] at q
    have s : r^2 ≤ r^(1+α) :=
      by
        rw [←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge p o (by norm_num; linarith [k.lt])
    exact q.trans (mul_le_mul (by linarith) (t.time.trans s) (abs_nonneg _) (by positivity))
  apply (abs_sub _ _).trans
  apply (add_le_add (h.estimates.sup [] (by decide) y b) (h.estimates.sup [] (by decide) x a)).trans
  rw [←two_mul]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow o (by linarith [k.pos]))

theorem Tower.first (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M)
    (l : degree w ≤ 1) : First T α (V w) z := by
  refine ⟨?_,local_word k h n (by omega),?_,fun i => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y a using (frechet k h n a l).differentiableAt
  · rcases l.eq_or_lt with g|g
    · exact ⟨_,self_mem_nhdsWithin,M,n,h.estimates.sup w (by omega),
        h.estimates.time w (by omega)⟩
    obtain rfl := word_zero (show degree w = 0 by omega)
    exact half k h n
  apply (local_word (w:=some i::w) k h n (by simp [cost]; omega)).congr
  filter_upwards [self_mem_nhdsWithin] with y a using (ds_eq k h n i l a).symm

theorem Tower.second (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M) (p : 0 < T) :
    Second T α (V []) z := by
  refine ⟨?_,first k h n (by decide),fun i => ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y a using smooth k h n a
  · apply (first (w:=[some i]) k h n (by simp [cost])).congr
    filter_upwards [self_mem_nhdsWithin] with y a using (ds_eq k h n i (by decide) a).symm
  apply (local_word (w:=dt) k h n le_rfl).congr
  filter_upwards [self_mem_nhdsWithin] with y a using (rate_eq h p a).symm

end Ricci5.AtlasHeat
