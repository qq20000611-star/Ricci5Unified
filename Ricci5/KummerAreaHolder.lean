import Ricci5.KummerAreaDecay
import Ricci5.KummerBoxAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Hölder control at every fixed spatial and parameter order.
The decay constant is uniform in the background and the chart. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open GaugeWeight

theorem AreaDecay.holder {κ : Type} {δ r C α : ℝ} {l : List (Option I)}
    {f : BackgroundScale → SchauderPatch → κ → ℝ × E → ℝ}
    (h : AreaDecay δ r C l f) (hc : 0 < C) (hd : 0 < δ) (le : δ ≤ 1/4)
    (ha : 0 < α) (hb : α < 1) {P : BackgroundScale} {A : SchauderPatch}
    {y : Resolved} {b : ℝ} (small : SmallScale P r) (valid : A.valid P y δ)
    (hit : b ∈ ball (1:ℝ) (1/2)) (i : κ) :
    Box (closedBall A.center (δ/2)) (δ/2) α
      (fun x => mixD l (f P A i) (b,x)) (C * (P.a / radiusAt P.a y)^4) := by
  have pos : 0 ≤ C * (P.a / radiusAt P.a y)^4 := by positivity
  have near := closedBall_subset_ball (x:=A.center) (half_lt_self hd)
  have bound := h small valid b hit i
  refine ⟨pos,fun x hx => (bound x (near hx)).1,?_⟩
  intro x hx z hz
  have size : dist x z ≤ 1 := by
    linarith [dist_triangle_right x z A.center,mem_closedBall.mp hx,mem_closedBall.mp hz]
  have pw : dist x z ≤ dist x z ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
  have sh : (δ/2)^α ≤ 1 :=
    Real.rpow_le_one (half_pos hd).le (by linarith) ha.le
  rw [← dist_eq_norm]
  exact (mul_le_of_le_one_left (abs_nonneg _) sh).trans
    (((bound x (near hx)).2 z (near hz)).trans (mul_le_mul_of_nonneg_left pw pos))

theorem area_metric_holder {α δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), l ≠ [] →
      ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
        SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2), ∀ i j,
        Box (closedBall A.center (δ/2)) (δ/2) α
          (fun x => mixD l (areaEntry P A i j) (b,x)) (C * (P.a / radiusAt P.a y)^4) := by
  obtain ⟨r,hr,get⟩ := area_mixed_decay hd le
  refine ⟨r,hr,?_⟩
  intro l ne
  obtain ⟨C,hc,h⟩ := get l ne
  exact ⟨C,hc,fun small valid _ hit i j => h.holder hc hd le ha hb small valid hit (i,j)⟩

end Ricci5.Kummer.RealGeometry
