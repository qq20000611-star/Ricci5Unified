import Ricci5.KummerBochnerRational

/-! # Spatial Lipschitz control inside the parabolic slab -/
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

open Metric

def full (F : Field) (z : Y) := fderiv ℝ (slice F z.1) z.2

theorem full_eq (F : Field) (z : Y) :
    full F z = ∑ i, ds i F z • EuclideanSpace.proj i := by
  ext x
  exact (vec_expand (full F z) x).trans (grad_apply (fun i => ds i F z) x).symm

theorem full_cont (a : First T α F z) (k : Fraction α) (m : slab T ∈ 𝓝 z) :
    ContinuousAt (full F) z := by
  simp only [show full F = _ from funext (full_eq F)]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((a.one i).cont k).continuousAt m).smul continuousAt_const

theorem box_mem {p : Y → Prop} (e : ∀ᶠ y in 𝓝 z, p y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball z r, ∀ x ∈ ball y r, p x := by
  obtain ⟨r,l,b⟩ := Metric.eventually_nhds_iff.mp e
  refine ⟨r/2,half_pos l,fun y h x u => b ?_⟩
  rw [Metric.mem_ball] at h u
  exact (dist_triangle x y z).trans_lt (by linarith)

theorem spatial_lip (a : First T α F z) (k : Fraction α) (m : slab T ∈ 𝓝 z) :
    ∃ S ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S,
      |F y - F (y.1,x.2)| ≤ C * dist y.2 x.2 := by
  let C := ‖full F z‖+1
  have d : ∀ᶠ y in 𝓝 z, SpatialAt F y ∧ ‖full F y‖ < C := by
    have v := a.near
    rw [nhdsWithin_eq_nhds.mpr m] at v
    exact v.and ((full_cont a k m).norm (gt_mem_nhds (show ‖full F z‖ < C by dsimp [C]; linarith)))
  obtain ⟨r,p,b⟩ := Metric.eventually_nhds_iff.mp d
  refine ⟨ball z r,ball_mem_nhds _ p,C,by unfold C; positivity,fun x h y l => ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at h l
  have u (v) (g : v ∈ ball z.2 r) := b (show dist (y.1,v) z < r by
    rw [Prod.dist_eq,max_lt_iff]; exact ⟨l.1,g⟩)
  rw [dist_eq_norm,←Real.norm_eq_abs]
  exact (convex_ball z.2 r).norm_image_sub_le_of_norm_fderiv_le (f:=slice F y.1)
    (fun v g => (u v g).1) (fun v g => (u v g).2.le) h.2 l.2

end Ricci5.HeatChange
