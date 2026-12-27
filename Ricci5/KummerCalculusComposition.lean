import Ricci5.KummerCalculusGradient

/-! # Smooth composition in the parabolic Hölder classes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Calculus

open Kummer.AxisHeat AtlasHeat Parametrix
open ProductAtlas (Mild mild)
variable {I : Type} [Fintype I] {T α : ℝ} {F : I → Field} {φ : (I → ℝ) → ℝ} {z : Y}

theorem close (k : Fraction α) (h : ∀ i, First T α (F i) z) :
    ContinuousWithinAt (vec F) (slab T) z := (Mild.pi fun i => mild k (h i).zero).cont

theorem derivative (k : Fraction α) (h : ∀ i, First T α (F i) z)
    (s : ContDiffAt ℝ 2 φ (vec F z)) :
    ∀ᶠ y in 𝓝[slab T] z, SpatialAt (post φ F) y ∧
      ∀ j, ds j (post φ F) y = ∑ i, post (partialAt φ i) F y * ds j (F i) y := by
  filter_upwards [(close k h).eventually (s.eventually (by norm_num)),
    eventually_all.mpr fun i => (h i).near] with y a d
  exact spatial d (a.differentiableAt (by norm_num))

theorem partial_smooth {x : I → ℝ} {n : WithTop ℕ∞} (s : ContDiffAt ℝ (n+1) φ x) (i : I) :
    ContDiffAt ℝ n (partialAt φ i) x :=
  (s.fderiv_right (m:=n) le_rfl).clm_apply contDiffAt_const

theorem first (k : Fraction α) (h : ∀ i, First T α (F i) z)
    (s : ContDiffAt ℝ 2 φ (vec F z)) : First T α (post φ F) z := by
  have d := derivative k h s
  have a := s.of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num)
  refine ⟨d.mono fun _ e => e.1,zero k (fun i => (h i).zero) a,half k h a,fun j => ?_⟩
  exact (Local.total fun i => (zero k (fun l => (h l).zero)
    (partial_smooth (n:=1) s i)).mul ((h i).one j)).congr
      (d.mono fun _ e => (e.2 j).symm)

theorem smooth_at (s : ContDiffAt ℝ 2 φ (vec F z)) (h : ∀ i, Smooth T (F i) z) :
    Smooth T (post φ F) z := by
  have a : ContDiffAt ℝ 2 (fun x => vec F (z.1,x)) z.2 :=
    contDiffAt_pi.mpr fun i => (h i).space
  have b : DifferentiableWithinAt ℝ (fun t => vec F (t,z.2)) (Icc 0 T) z.1 :=
    differentiableWithinAt_pi.mpr fun i => (h i).time
  exact ⟨s.comp z.2 (f:=fun x => vec F (z.1,x)) a,(s.differentiableAt (by norm_num)).comp_differentiableWithinAt z.1 b⟩

end Ricci5.Calculus
