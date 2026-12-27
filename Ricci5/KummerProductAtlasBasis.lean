import Ricci5.KummerProductAtlasSample

/-! # Expansion of the value and first derivative jet in scalar probes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

def lower (v : Fibre) (w : Ix → Fibre) :=
  ∑ d, (v d • testD d + ∑ i, w i d • testB d i)

theorem testB_sum (w : Ix → Fibre) :
    (∑ d, ∑ i, w i d • testB d i).d = ∑ i,
      (ContinuousLinearMap.proj i : Space5 →L[ℝ] ℝ).smulRight (build (w i)) := by
  rw [Finset.sum_comm]
  apply Spatial.ext
  intro k
  simp [Jet.d,testB,_root_.sum_apply,_root_.smul_apply,Prod.snd_sum,Prod.fst_sum,
    unit,Pi.single_apply,compose]

theorem lower_val (v : Fibre) (w : Ix → Fibre) : (lower v w).val = build v := by
  simp [lower,testD,testB,Jet.val,Jet.const,Prod.fst_sum,compose]

theorem lower_d (v : Fibre) (w : Ix → Fibre) (k : Ix) :
    (lower v w).d (unit k) = build (w k) := by
  rw [lower,Finset.sum_add_distrib,Jet.add_d,testB_sum]
  simp [testD,Jet.const,Jet.d,Prod.snd_sum,_root_.sum_apply,unit,Pi.single_apply]

theorem lower_rep {v : Fibre} {w : Ix → Fibre} (f : l.val = build v)
    (e : ∀ i, l.d (unit i) = build (w i)) : low l = lower v w := by
  refine Prod.ext (f.trans (lower_val v w).symm) (Prod.ext ?_ ?_)
  · change l.d = (lower v w).d
    exact Spatial.ext fun i => (e i).trans (lower_d v w i).symm
  · simp [low,lower,testD,testB,Jet.const,Prod.snd_sum]

end Ricci5.ProductAtlas
