import Ricci5.KummerA3MaterialInverse

/-! # Diffusion on an axial box from the logarithmic time derivative bound -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Ricci5.PeriodMoments
variable {s : Slab} {b : Box} {C D α : ℝ}

/-- The interval can be clipped to the open time slab. On this
    interval the slow length is comparable to its central value b.L. -/
structure Diffusion (s : Slab) (b : Box) (C D : ℝ) where
  I : Set ℝ
  convex : I.OrdConnected
  open_set : IsOpen I
  contains : ∀ x ∈ b.domain, b.t x ∈ I
  upper : ∀ t ∈ I, 0 < s.c t ∧ s.c t ≤ C
  rate : ∀ t ∈ I, ∃ d : ℝ, HasDerivAt (fun r => Real.log (s.c r)) d t ∧ |d| ≤ D/b.L^2
  size : 0 ≤ C
  budget : 0 ≤ D

namespace Diffusion
variable (d : Diffusion s b C D)
include d

theorem derivative {t : ℝ} (h : t ∈ d.I) :
    ∃ v, HasDerivAt s.c v t ∧ |v| ≤ C*(D/b.L^2) := by
  obtain ⟨v,e,k⟩ := d.rate _ h
  refine ⟨s.c t*v,?_,?_⟩
  · have q := e.exp
    rw [Real.exp_log (d.upper _ h).1] at q
    apply q.congr_of_eventuallyEq
    filter_upwards [d.open_set.mem_nhds h] with x hx
    exact (Real.exp_log (d.upper _ hx).1).symm
  rw [abs_mul,abs_of_pos (d.upper _ h).1]
  exact mul_le_mul (d.upper _ h).2 k (abs_nonneg _) d.size

theorem ordered {x y : ℝ} (u : x ∈ d.I) (v : y ∈ d.I) (p : x < y) :
    |s.c y-s.c x| ≤ C*(D/b.L^2)*|y-x| := by
  choose! f g h using fun (t : ℝ) (h : t ∈ d.I) => d.derivative h
  have j := d.convex.out u v
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope _ f p
    (show ContinuousOn s.c (Icc x y) from fun t ht => (g t (j ht)).continuousAt.continuousWithinAt)
    (fun t ht => g t (j (Ioo_subset_Icc_self ht)))
  rw [← (eq_div_iff (sub_pos.mpr p).ne').mp e,abs_mul]
  exact mul_le_mul_of_nonneg_right (h r (j (Ioo_subset_Icc_self hr))) (abs_nonneg _)

theorem lip {x y : ℝ} (u : x ∈ d.I) (v : y ∈ d.I) :
    |s.c x-s.c y| ≤ C*(D/b.L^2)*|x-y| := by
  rcases lt_trichotomy x y with k|rfl|k
  · rw [abs_sub_comm,abs_sub_comm x]
    exact d.ordered u v k
  · simp
  exact d.ordered v u k
end Diffusion

end Fibre

end Ricci5.Kummer.MovingCap
