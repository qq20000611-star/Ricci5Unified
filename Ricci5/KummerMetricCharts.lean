import Ricci5.KummerReadEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Separate the regularity of the metric from the two fields of the
equation. The radius on which the final tests hold is chosen only once. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

def MetricCharts (Ω : Set E) (α : ℝ) (g : ℕ → MetricField) : Prop :=
  ∀ p∈Ω, ∃ s L : ℝ, 0<s ∧ ∀ᶠ n in atTop,
    (∀ x∈closedBall p s, RegularAt (g n) x) ∧ ConnectionBounds (g n) 1 (closedBall p s) s α L

def FieldsAt (p : E) (α : ℝ) (b q : ℕ → E → E) : Prop :=
  ∃ s J : ℝ, 0<s ∧ ∀ᶠ n in atTop, ContDiffOn ℝ (⊤ : ℕ∞) (b n) (closedBall p s) ∧
    ∀ j, Box (closedBall p s) s α (entries (q n) j) J

theorem assemble_fields {Ω : Set E} {g : ℕ → MetricField} {b q : ℕ → E → E}
    (ha : 0≤α) (metric : MetricCharts Ω α g)
    (v : ∀ p∈Ω, ValueAt p g b) (d : ∀ p∈Ω, FieldsAt p α b q) :
    OriginalData Ω α g b q := by
  intro x hx
  obtain ⟨r,L,hr,M⟩ := metric x hx
  obtain ⟨s,U,hs,hu,V⟩ := v x hx
  obtain ⟨t,J,ht,F⟩ := d x hx
  let w := min (min r s) (t/2)
  have hw : 0<w := lt_min (lt_min hr hs) (half_pos ht)
  have wr : w≤r := (min_le_left _ _).trans (min_le_left _ _)
  have ws : w≤s := (min_le_left _ _).trans (min_le_right _ _)
  have wt : w<t := (min_le_right _ _).trans_lt (half_lt_self ht)
  have ir := closedBall_subset_closedBall (x:=x) wr
  have it := closedBall_subset_closedBall (x:=x) wt.le
  refine ⟨w,U,J,L,hw,?_⟩
  filter_upwards [M,V,F] with n hn vn fn
  have reg : ∀ y∈closedBall x w, RegularAt (g n) y := fun _ hy => hn.1 _ (ir hy)
  refine ⟨⟨ball x t,hw,hu,isOpen_ball,closedBall_subset_ball wt,?_,?_⟩,
    reg,hn.2.restrict ir hw.le wr ha,fun j => (fn.2 j).restrict it hw.le wt.le ha⟩
  · exact contDiffOn_pi.mp (fn.1.mono ball_subset_closedBall)
  · exact fun j y hy => vn y (closedBall_subset_closedBall ws hy)
      (reg y hy).positive.self_of_nhds j

end Physical
end Ricci5.Kummer.Concentration
