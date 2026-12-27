import Ricci5.KummerA5History

/-! # Folding an integrable function on a strip onto one fundamental period -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

def turn (H : Set ℝ) := H ×ˢ Ico (-Real.pi) Real.pi
def timeTile (H : Set ℝ) (k : ℤ) := (H ×ˢ (univ : Set ℝ)) ∩ tile k
def fold (g : Fn) (v : Point) := ∑' k, g (v+offset k)

variable {H : Set ℝ} {g : Fn}

theorem turn_meas (h : MeasurableSet H) : MeasurableSet (turn H) :=
  h.prod measurableSet_Ico

theorem timeTile_meas (h : MeasurableSet H) (k : ℤ) : MeasurableSet (timeTile H k) :=
  (h.prod MeasurableSet.univ).inter (tile_meas k)

theorem timeTile_full (H : Set ℝ) : (⋃ k, timeTile H k) = H ×ˢ (univ : Set ℝ) := by
  simp only [timeTile,←inter_iUnion,tile_full,inter_univ]

theorem timeTile_disj (H : Set ℝ) : Pairwise (Function.onFun Disjoint (timeTile H)) :=
  fun _ _ e => (tile_disj e).mono inter_subset_right inter_subset_right

theorem timeTile_preimage (H : Set ℝ) (k : ℤ) :
    (fun v => v+offset k) ⁻¹' timeTile H k = turn H := by
  ext v
  simp only [mem_preimage,timeTile,tile,mem_inter_iff,mem_ofPred,toIcoDiv_eq_iff,
    turn,mem_prod,offset,Prod.fst_add,Prod.snd_add,add_zero,add_sub_cancel_right,
    mem_univ,and_true]
  rw [show -Real.pi+period = Real.pi by unfold period; ring]

theorem timeTile_shift (h : MeasurableSet H) (k : ℤ) :
    MeasurePreserving (fun v => v+offset k) (volume.restrict (turn H))
      (volume.restrict (timeTile H k)) := by
  rw [←timeTile_preimage H k]
  exact (measurePreserving_add_right volume _).restrict_preimage (timeTile_meas h _)

theorem folded_integral (h : MeasurableSet H) (i : IntegrableOn g (H ×ˢ univ)) :
    IntegrableOn (fold g) (turn H) ∧
      (∫ v in H ×ˢ univ, g v) = ∫ v in turn H, fold g v := by
  have a (k : ℤ) : IntegrableOn (fun v => g (v+offset k)) (turn H) :=
    ((timeTile_shift h k).integrable_comp_emb
      (MeasurableEquiv.addRight _).measurableEmbedding).mpr (i.mono_set inter_subset_left)
  rw [←timeTile_full H] at i
  have s := (hasSum_integral_iUnion (timeTile_meas h) (timeTile_disj H) i.norm).summable
  have b : Summable (fun k => ∫ v in turn H, ‖g (v+offset k)‖) := by
    apply s.congr
    exact fun k => ((timeTile_shift h k).integral_comp
      (MeasurableEquiv.addRight _).measurableEmbedding (fun v => ‖g v‖)).symm
  refine ⟨integrable_series a b,?_⟩
  rw [←timeTile_full H,integral_iUnion (timeTile_meas h) (timeTile_disj H) i]
  refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm a b)
  exact tsum_congr fun k => ((timeTile_shift h k).integral_comp
    (MeasurableEquiv.addRight _).measurableEmbedding g).symm

end Ricci5.Kummer.Terminal
