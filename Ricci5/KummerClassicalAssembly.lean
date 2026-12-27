import Ricci5.KummerClassicalFrame
import Ricci5.KummerClassicalMetrics
import Ricci5.KummerClassicalFields
import Ricci5.KummerOnBallTools

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The metric, source and solutions can be controlled on different
balls. Restrict all four sets of hypotheses to their common radius
before changing frame and applying the classical interior estimate. -/
noncomputable section
open Set Filter Topology Metric Matrix
namespace Ricci5.Kummer.Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame

theorem assemble_classical {α : ℝ} {m : ℕ → SecondOrder.MetricField} {p : E}
    {v f : ℕ → E → E} {A : Square} (ha : 0 < α) (hb : α < 1) (pos : A.PosDef)
    (conv : Tendsto (fun n => m n p) atTop (𝓝 A))
    (metric : ∃ s L : ℝ, 0 < s ∧ ∀ᶠ n in atTop,
      (∀ x ∈ closedBall p s, RegularAt (m n) x) ∧
      ConnectionBounds (m n) 1 (closedBall p s) s α L)
    (sm : SmoothMetricAt p m) (src : SourceAt p α f)
    (rows : ∃ s U : ℝ, 0 < s ∧ ∀ᶠ n in atTop,
      (∃ B, OnBall (v n) p s α B) ∧ (∀ x ∈ closedBall p s, ‖v n x‖ ≤ U) ∧
      ∀ x ∈ closedBall p s, roughOne (m n) (v n) x = f n x) :
    InteriorAt p α v := by
  apply ClassicalTests.interior ha hb pos conv
  obtain ⟨r,L,hr,M⟩ := metric
  obtain ⟨s,hs,H⟩ := sm
  obtain ⟨t,J,ht,F⟩ := src
  obtain ⟨d,U,hd,V⟩ := rows
  let w := min (min r s) (min t d)
  have hw : 0 < w := lt_min (lt_min hr hs) (lt_min ht hd)
  have wr : w ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have ws : w ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have wt : w ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have wd : w ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have ir := closedBall_subset_closedBall (x:=p) wr
  have it := closedBall_subset_closedBall (x:=p) wt
  have id := closedBall_subset_closedBall (x:=p) wd
  refine original_classical_tests (frame_unit pos) ha (U:=U) (J:=J) (L:=L) hw ?_
  filter_upwards [M,H,F,V] with n hn sn fn vn
  obtain ⟨⟨B,b⟩,value,eq⟩ := vn
  refine ⟨⟨B,b.mono id le_rfl⟩,fun _ hx => value _ (id hx),fun _ hx => hn.1 _ (ir hx),
    fun _ hx => sn _ (closedBall_subset_closedBall ws hx),
    hn.2.restrict ir hw.le wr ha.le,fun j => ?_⟩
  refine box_congr ((fn j).restrict it hw.le wt ha.le) ?_
  intro x hx
  rw [one_mul,eq x (id hx)]
  rfl

end Ricci5.Kummer.Concentration.Physical.CutMetric
