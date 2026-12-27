import Ricci5.CapMultiplierSpace
import Ricci5.CapCausalInverse

/-! Contractive extension of a periodic multiplier by freezing the last
time, and cumulative norms on the finite time cylinder. -/
noncomputable section
open Set
namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.CapMoments
variable {T L α t s : ℝ}

def stop (ht : 0≤t) (x : Cylinder T) : Cylinder T :=
  ⟨⟨x.val.z,min x.val.t t⟩,le_min x.property.1 ht,(min_le_left _ _).trans x.property.2⟩

theorem stop_dist (ht : 0≤t) (x y : Cylinder T) :
    dist (stop ht x) (stop ht y)≤dist x y := by
  change |x.val.z-y.val.z|+Real.sqrt |min x.val.t t-min y.val.t t|≤
    |x.val.z-y.val.z|+Real.sqrt |x.val.t-y.val.t|
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
  simpa using abs_min_sub_min_le_max x.val.t t y.val.t t

theorem stop_bound (hα : 0≤α) (ht : 0≤t) (v : Space T L α) :
    BoxBound univ α (fun x => value v (stop ht x)) ‖v‖ where
  size _ _ := (control v).size _ (mem_univ _)
  diff x _ y _ := ((control v).diff _ (mem_univ _) _ (mem_univ _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (stop_dist ht x y) hα) (norm_nonneg _))

def freeze (hα : 0≤α) (ht : 0≤t) (v : Space T L α) : Space T L α :=
  ofBound (fun x => value v (stop ht x)) (fun x => periodic v (stop ht x))
    (norm_nonneg _) (stop_bound hα ht v)

@[simp] theorem freeze_value (hα : 0≤α) (ht : 0≤t) (v : Space T L α) (x : Cylinder T) :
    value (freeze hα ht v) x=value v (stop ht x) := rfl

theorem freeze_bound (hα : 0≤α) (ht : 0≤t) (v : Space T L α) :
    ‖freeze hα ht v‖≤‖v‖ := norm_le (norm_nonneg _) (stop_bound hα ht v)

theorem freeze_twice (hα : 0≤α) (hs : 0≤s) (ht : 0≤t) (hst : s≤t) (v : Space T L α) :
    freeze hα hs (freeze hα ht v)=freeze hα hs v := by
  apply ext
  intro x
  simp only [freeze_value]
  have id : stop ht (stop hs x)=stop hs x := by
    apply Subtype.ext
    change AxialPoint.mk x.val.z (min (min x.val.t s) t)=AxialPoint.mk x.val.z (min x.val.t s)
    rw [min_eq_left ((min_le_right _ _).trans hst)]
  rw [id]

theorem freeze_last (hα : 0≤α) (ht : 0≤t) (hT : T≤t) (v : Space T L α) :
    freeze hα ht v=v := by
  apply ext
  intro x
  rw [freeze_value]
  have id : stop ht x=x := by
    apply Subtype.ext
    change AxialPoint.mk x.val.z (min x.val.t t)=x.val
    rw [min_eq_left (x.property.2.trans hT)]
  rw [id]

theorem freeze_sub (hα : 0≤α) (ht : 0≤t) (v w : Space T L α) :
    freeze hα ht (v-w)=freeze hα ht v-freeze hα ht w := by
  apply ext
  intro x
  rfl

theorem freeze_add (hα : 0≤α) (ht : 0≤t) (v w : Space T L α) :
    freeze hα ht (v+w)=freeze hα ht v+freeze hα ht w := by
  apply ext
  intro x
  rfl

end Ricci5.PeriodMoments.AxialHolder
