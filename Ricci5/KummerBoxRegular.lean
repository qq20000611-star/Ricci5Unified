import Ricci5.KummerBoxJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform Hölder bounds on the real coefficient slopes of the
rough operator. The half-ball has diameter at most one. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance regBoxJet1 : NormedAddCommGroup FullJet := inferInstance
local instance regBoxJet2 : NormedSpace ℝ FullJet := inferInstance
local instance regBoxJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance regBoxJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → SecondOrder.MetricField}

theorem SmoothMetricBox.jet_bound {α : ℝ} (h : SmoothMetricBox S o t ρ δ g)
    (hd : 0 < δ) (le : δ ≤ 1) (ha : 0 < α) (hb : α < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ {p : Resolved → SchauderPatch} (a : Resolved → X),
      (∀ y, a y ∈ S) → (∀ y, o (a y) = (p y).center) →
      (∀ y j, ∀ x ∈ closedBall (p y).center (δ/2), ‖boxJet g a t y j x‖ ≤ M) ∧
      (∀ y j, ∀ x ∈ closedBall (p y).center (δ/2),
        ∀ z ∈ closedBall (p y).center (δ/2),
          ‖boxJet g a t y j x - boxJet g a t y j z‖ ≤ M * dist x z ^ α) := by
  obtain ⟨M,hm,b⟩ := h.slope_bound
  have mid := mem_closedBall_self (x:=t) h.radius.le
  have radius := (half_lt_self hd).le
  refine ⟨M,hm,?_⟩
  intro p a mem center
  constructor
  · intro y j x hx
    rw [← center] at hx
    exact (b (a y) (mem y) t mid j x (closedBall_subset_closedBall radius hx)).1
  · intro y j x hx z hz
    rw [← center] at hx hz
    have size : dist x z ≤ 1 := by
      linarith [dist_triangle_right x z (o (a y)),mem_closedBall.mp hx,mem_closedBall.mp hz]
    have pw : dist x z ≤ dist x z ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
    exact ((b (a y) (mem y) t mid j x (closedBall_subset_closedBall radius hx)).2.2 z
      (closedBall_subset_closedBall radius hz)).trans (mul_le_mul_of_nonneg_left pw hm.le)

end Ricci5.Kummer.RealGeometry
