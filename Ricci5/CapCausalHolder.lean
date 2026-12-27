import Ricci5.CapTimeRestriction

/-! From local feedback estimates to estimates on all preceding times.
The past is frozen at its endpoint when its contribution is subtracted.
A mixed Hölder quotient across the joining time is controlled by replacing
the earlier point by its projection onto the joining time. -/
noncomputable section
open Set
namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.CapMoments
variable {T L α s t : ℝ} {K : Space T L α →L[ℝ] Space T L α}

def Causal (K : Space T L α →L[ℝ] Space T L α) : Prop :=
  ∀ t : ℝ, ∀ v w, (∀ x : Cylinder T, x.val.t≤t → value v x=value w x) →
    ∀ x : Cylinder T, x.val.t≤t → value (K v) x=value (K w) x

def LocalGain (K : Space T L α →L[ℝ] Space T L α) (h : ℝ) : Prop :=
  ∀ s∈Ico (0:ℝ) T, ∀ v : Space T L α, (0<s → ∀ x : Cylinder T, x.val.t≤s → value v x=0) →
    BoxBound {x : Cylinder T | x.val.t∈Icc s (s+h)} α (value (K v)) (‖v‖/4)

def start (hs : s∈Icc 0 T) (x : Cylinder T) : Cylinder T :=
  ⟨⟨x.val.z,max x.val.t s⟩,x.property.1.trans (le_max_left _ _),max_le x.property.2 hs.2⟩

theorem start_dist (hs : s∈Icc 0 T) (x y : Cylinder T) :
    dist (start hs x) (start hs y)≤dist x y := by
  change |x.val.z-y.val.z|+Real.sqrt |max x.val.t s-max y.val.t s|≤
    |x.val.z-y.val.z|+Real.sqrt |x.val.t-y.val.t|
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
  simpa using abs_max_sub_max_le_max x.val.t s y.val.t s

theorem stop_fix (ht : 0≤t) (x : Cylinder T) (hx : x.val.t≤t) : stop ht x=x := by
  apply Subtype.ext
  change AxialPoint.mk x.val.z (min x.val.t t)=x.val
  rw [min_eq_left hx]

theorem past_gain (hα : 0≤α) {h : ℝ} (hh : 0<h) (caus : Causal K)
    (gain : LocalGain K h) (hT : 0<T) (hs : 0≤s) (v : Space T L α)
    (past : 0<s → ∀ x : Cylinder T, x.val.t≤s → value v x=0) :
    ‖freeze hα (add_nonneg hs hh.le) (K v)‖≤‖freeze hα (add_nonneg hs hh.le) v‖/4 := by
  have ht := add_nonneg hs hh.le
  let w := freeze hα ht v
  have onpast (x : Cylinder T) (hx : x.val.t≤s+h) : value v x=value w x := by
    simp only [w,freeze_value,stop_fix ht x hx]
  have wpast (pos : 0<s) (x : Cylinder T) (hx : x.val.t≤s) : value w x=0 :=
    (onpast x (hx.trans (le_add_of_nonneg_right hh.le))).symm.trans (past pos x hx)
  by_cases l : s<T
  · have hsT : s∈Icc 0 T := ⟨hs,l.le⟩
    let r := fun x : Cylinder T => start hsT (stop ht x)
    have inBox (x) : (r x).val.t∈Icc s (s+h) :=
      ⟨le_max_right _ _,max_le (min_le_right _ _) (le_add_of_nonneg_right hh.le)⟩
    have eq (x : Cylinder T) : value (freeze hα ht (K v)) x=value (K w) (r x) := by
      rw [freeze_value,caus _ _ _ onpast _ (min_le_right _ _)]
      by_cases before : (stop ht x).val.t<s
      · have pos := lt_of_le_of_lt (stop ht x).property.1 before
        have kzero (y : Cylinder T) (hy : y.val.t≤s) : value (K w) y=0 := by
          have zero : ∀ u : Cylinder T, u.val.t≤s → value w u=value (0:Space T L α) u := wpast pos
          rw [caus _ _ _ zero y hy,map_zero]
          rfl
        exact (kzero _ before.le).trans (kzero _ (max_le before.le le_rfl)).symm
      · have same : r x=stop ht x := by
          apply Subtype.ext
          change AxialPoint.mk (stop ht x).val.z (max (stop ht x).val.t s)=(stop ht x).val
          rw [max_eq_left (le_of_not_gt before)]
        rw [same]
    have b := gain s ⟨hs,l⟩ w wpast
    apply norm_le (by positivity)
    constructor
    · intro x _
      rw [eq]
      exact b.size _ (inBox x)
    · intro x _ y _
      rw [eq,eq]
      exact (b.diff _ (inBox x) _ (inBox y)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg ((start_dist hsT _ _).trans (stop_dist ht x y)) hα)
        (by positivity))
  · have pos : 0<s := by linarith
    have zero : v=0 := by
      apply ext
      intro x
      exact past pos _ (x.property.2.trans (le_of_not_gt l))
    rw [zero,map_zero]
    simp [freeze_last hα ht ((le_of_not_gt l).trans (le_add_of_nonneg_right hh.le))]
end Ricci5.PeriodMoments.AxialHolder
