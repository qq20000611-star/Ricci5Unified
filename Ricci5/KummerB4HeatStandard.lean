import Ricci5.KummerB4HeatFive
import Ricci5.KummerB4HeatEuclidean

/-! # Explicit Euclidean reference and inverse using the five coordinate covectors -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}

def metric : Form (Space Four) :=
  bundle (fun x => bundle (fun y => inner ℝ (five x) (five y))
      (by intros; rw [map_add,inner_add_right])
      (by intros; rw [map_smul,real_inner_smul_right,smul_eq_mul]))
    (by intros; apply ContinuousLinearMap.ext; intro; simp [inner_add_left])
    (by intros; apply ContinuousLinearMap.ext; intro; simp [real_inner_smul_left])

theorem metric_eq : Euclidean five metric := fun _ _ => rfl

theorem coercive : Elliptic 1 metric := by
  intro x
  rw [one_mul,metric_eq,real_inner_self_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Prod.norm_def]
  exact max_le (by simpa [five] using PiLp.norm_apply_le (five x) 0)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      by simpa [five] using PiLp.norm_apply_le (five x) i.succ)

def sharp : Sharp (Space Four) :=
  bundle (fun l => ∑ i : Ix, l (five.symm (e i)) • five.symm (e i))
    (by intros; simp [add_smul,Finset.sum_add_distrib])
    (by intros; simp [Finset.smul_sum,mul_smul])

theorem standard_dual (i : Ix) : metric (five.symm (e i)) = (euclidean five).l i := by
  apply ContinuousLinearMap.ext
  intro y
  rw [metric_eq,LinearEquiv.apply_symm_apply,e,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem standard : (Jet.const metric).Metric sharp := by
  refine ⟨⟨fun x y => real_inner_comm (five y) (five x),fun _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ => rfl⟩,coercive.positive one_pos,?_,?_⟩
  · intro l
    change metric (∑ i : Ix, l (five.symm (e i)) • five.symm (e i)) = _
    apply ContinuousLinearMap.ext
    intro y
    simp only [map_sum,map_smul,standard_dual,sum_apply,smul_apply]
    have h := congrArg l ((euclidean five).expand y)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans h
  intro x
  change (∑ i : Ix, metric x (five.symm (e i)) • five.symm (e i)) = _
  have u (i : Ix) : metric x (five.symm (e i)) = (euclidean five).l i x := by
    rw [←standard_dual,metric_eq,metric_eq,real_inner_comm]
  simp only [u]
  exact (euclidean five).expand x

end FlatCylinder

end Ricci5.Kummer.Residual
