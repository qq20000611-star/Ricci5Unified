import Ricci5.KummerHeatChangeTime

/-! # Parabolic Hölder and time seminorms under a time-dependent C¹ coordinate map -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {f g : Y → Y}

structure MapAt (f : Y → Y) (z : Y) : Prop where
  c : ContDiffAt ℝ 1 f z
  time : ∀ᶠ y in 𝓝 z, (f y).1 = y.1

namespace MapAt
variable (a : MapAt f z)
include a

theorem localComp (k : Fraction α) (m : slab T ∈ 𝓝 (f z))
    (h : Local T α F (f z)) : Local T α (F ∘ f) z := by
  obtain ⟨C,D,d,u⟩ := a.c.exists_lipschitzOnWith
  obtain ⟨S,e,M,p,v,o⟩ := h
  rw [nhdsWithin_eq_nhds.mpr m] at e
  let L := max 1 (C:ℝ)
  have j : 1 ≤ L := le_max_left _ _
  have c : (C:ℝ) ≤ L := le_max_right _ _
  have b : 0 < L := zero_lt_one.trans_le j
  have r : ∀ᶠ x in 𝓝[slab T] z, f x ∈ S ∧ x ∈ D ∧ (f x).1 = x.1 :=
    mem_nhdsWithin_of_mem_nhds ((a.c.continuousAt.eventually e).and (Eventually.and d a.time))
  refine Local.of_bounds (M:=M) (N:=M*L^α+2*M) (fun x h => v _ h.1) ?_ r
  intro x l y w t n g
  simp only [Function.comp_apply]
  rcases le_total t 1 with s|s
  · have i : Near (f x) (f y) (L*t) := by
      refine ⟨?_,?_⟩
      · rw [←dist_eq_norm]
        exact (show dist (f y).2 (f x).2 ≤ dist (f y) (f x) by
          rw [Prod.dist_eq]; exact le_max_right _ _).trans
          ((u.dist_le_mul _ w.2.1 _ l.2.1).trans (mul_le_mul c (near_dist g s) dist_nonneg b.le))
      rw [l.2.2,w.2.2]
      exact g.time.trans (pow_le_pow_left₀ n.le (le_mul_of_one_le_left n.le j) _)
    refine (o l.1 w.1 (mul_pos b n) i).trans ?_
    rw [Real.mul_rpow b.le n.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply (abs_sub _ _).trans
  refine (add_le_add (v _ w.1) (v _ l.1)).trans ?_
  exact (show M+M ≤ M*L^α+2*M by nlinarith [show 0 ≤ M*L^α by positivity]).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow s k.pos.le))

theorem halfComp (k : Fraction α) (m : slab T ∈ 𝓝 (f z))
    (h : First T α F (f z)) : Half T α (F ∘ f) z := by
  obtain ⟨C,D,d,u⟩ := a.c.exists_lipschitzOnWith
  obtain ⟨S,e,M,p,v,o⟩ := tick_path h k m (L:=(C:ℝ)) (by positivity)
  have r : ∀ᶠ x in 𝓝[slab T] z, f x ∈ S ∧ x ∈ D ∧ (f x).1 = x.1 :=
    mem_nhdsWithin_of_mem_nhds ((a.c.continuousAt.eventually e).and (Eventually.and d a.time))
  refine ⟨_,r,M,p,fun x h => v _ h.1,?_⟩
  intro x l y w t n g j
  apply o _ l.1 _ w.1 t n
  · rw [l.2.2,w.2.2]; exact g.time
  have b : dist y x ≤ t^2 := by
    rw [Prod.dist_eq,Real.dist_eq,j,dist_self]
    exact max_le g.time (sq_nonneg t)
  exact (show dist (f y).2 (f x).2 ≤ dist (f y) (f x) by
    rw [Prod.dist_eq]; exact le_max_right _ _).trans
      ((u.dist_le_mul _ w.2.1 _ l.2.1).trans (mul_le_mul_of_nonneg_left b (by positivity)))

end MapAt

end Ricci5.HeatChange
