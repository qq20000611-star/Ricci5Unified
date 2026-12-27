import Ricci5.KummerCoreArithmetic
import Ricci5.KummerFlatRoughLimit
import Ricci5.KummerTorusWeightLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Descent and moving evaluation points in the flat exterior.
Taking the whole inverse image of the regular locus lets every deck
translation be checked using one and the same subsequence. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone LocalMetric LocalMetric.ShiftedSlice ChartCompactness
namespace Exterior

def domain : Set Source := wrap ⁻¹' regularPart

theorem domain_open : IsOpen domain := regular_open.preimage continuous_wrap

theorem wrap_onto : Surjective wrap := wrap_surjective

def rep (t : Torus) := (wrap_onto t).choose

theorem wrap_rep (t : Torus) : wrap (rep t) = t := (wrap_onto t).choose_spec

theorem rep_mem {t : Torus} (ht : t ∈ regularPart) : rep t ∈ domain := by
  change wrap (rep t) ∈ regularPart
  rwa [wrap_rep]

theorem translate_mem {t : Torus} {x : Source} (h : t + wrap x ∈ regularPart) :
    rep t + x ∈ domain := by
  change wrap (rep t + x) ∈ regularPart
  rwa [wrap_add,wrap_rep]

theorem lift_moving {t : ℕ → Torus} {p : Torus} (ht : Tendsto t atTop (𝓝 p)) :
    ∃ x : ℕ → Source, Tendsto x atTop (𝓝 (rep p)) ∧ ∀ᶠ n in atTop, wrap (x n) = t n := by
  have sub : Tendsto (fun n => t n - p) atTop (𝓝 0) := by simpa using! ht.sub_const p
  have z : centered 0 = 0 := centered_origin_eq
  refine ⟨fun n => rep p + centered (t n - p),?_,?_⟩
  · simpa only [comp_def,z,add_zero] using!
      ((continuous_centered.tendsto 0).comp sub).const_add (rep p)
  · filter_upwards [sub.eventually (closedBall_mem_nhds 0 (by norm_num : (0:ℝ)<1/4))] with n hn
    rw [wrap_add,wrap_rep,wrap_centered_quarter (mem_closedBall_zero_iff.mp hn),add_comm,sub_add_cancel]

theorem base_tip (b : Tip) : ∀ᶠ x : Source in 𝓝 0,
    FibreWeight.base (quotientPoint (halfPeriod b + wrap x)) = mass x := by
  have q : Continuous (fun x => quotientPoint (halfPeriod b + wrap x)) :=
    (show Continuous quotientPoint from continuous_quotient_mk').comp (continuous_const.add continuous_wrap)
  have near : radius b (quotientPoint (halfPeriod b + wrap 0)) < gateRadius := by
    rw [wrap_zero,add_zero,show quotientPoint (halfPeriod b)=tipPoint b from rfl,radius_tip]
    core_bound
  filter_upwards [(((continuous_radius b).comp q).tendsto 0).eventually_lt_const near,
    closedBall_mem_nhds (0:Source) coreRadius_pos] with x hx hn
  rw [FibreWeight.base_near b hx.le]
  change denomAt (halfPeriod b + (halfPeriod b + wrap x)) = _
  have small := mem_closedBall_zero_iff.mp hn
  have sm : ‖wrap x‖ ≤ 1/8 := (norm_basisWrap (toBasis x)).trans ((basis_small small).trans gate_le_eighth)
  have eq : halfPeriod b + halfPeriod b = 0 :=
    (congrArg (fun z => z + halfPeriod b) (neg_halfPeriod b).symm).trans (neg_add_cancel _)
  rw [← add_assoc,eq,zero_add,denomAt,centered_wrap_quarter small,
    max_eq_left (sub_nonpos.mpr sm),add_zero]

end Exterior
end Ricci5.Kummer.FlatHodge
