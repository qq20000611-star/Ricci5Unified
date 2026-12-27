import Ricci5.KummerPhysicalMetricTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On a ball with diameter at most one, a first derivative bound
controls the scaled Hölder norm for every exponent between zero and one. -/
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
namespace MetricBounds
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {m : MetricField} {α t L : ℝ} {S : Set E} {p x : E}


theorem box_first {f : E → ℝ} (ha : 0≤α) (hb : α≤1) (ht : 0<t) (hs : t≤1/2)
    (hL : 0≤L) (H : ∀ x∈closedBall p t, DifferentiableAt ℝ f x ∧ |f x|≤L ∧
      ∀ j, |D f j x|≤L) :
    Box (closedBall p t) t α f (4*L) := by
  refine ⟨by positivity,fun x hx => (H x hx).2.1.trans (by linarith),?_⟩
  intro x hx y hy
  have le : ‖x-y‖≤1 := by
    rw [← dist_eq_norm]
    have a := mem_closedBall.mp hx
    have b := mem_closedBall.mp hy
    linarith [dist_triangle_right x y p]
  have tt : t^α ≤ 1 := Real.rpow_le_one ht.le (by linarith) ha
  have est := (convex_closedBall p t).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (H z hz).1) (fun z hz =>
      scalar_derivative_bound _ hL (H z hz).2.2) hy hx
  rw [Real.norm_eq_abs] at est
  exact (mul_le_of_le_one_left (abs_nonneg _) tt).trans (est.trans
    (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (norm_nonneg _) le hb) (by positivity)))

theorem box_const (_ht : 0≤t) (S : Set E) (α : ℝ) :
    Box S t α (fun _ => (1/2:ℝ)) 1 := by
  refine ⟨zero_le_one,fun _ _ => by norm_num,?_⟩
  intro x _ y _
  simp only [sub_self,abs_zero,mul_zero,one_mul]
  exact Real.rpow_nonneg (norm_nonneg _) _

structure EntryBoxes (m : MetricField) (S : Set E) (t α L : ℝ) : Prop where
  inverse : ∀ i j, Box S t α (fun z => (m z)⁻¹ i j) L
  first : ∀ i j k, Box S t α (D (fun z => m z i j) k) L
  second : ∀ i j k b, Box S t α (D (D (fun z => m z i j) k) b) L

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
