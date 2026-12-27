import Ricci5.KummerRelativeMetric
import Ricci5.KummerJetGerm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full covector Laplacian is bounded on a common chart atlas
throughout the closed interval of relative cap scales. This estimate
is independent of any smallness requirement for inverting the operator. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance areaFullCoeffJet1 : NormedAddCommGroup FullJet := inferInstance
local instance areaFullCoeffJet2 : NormedSpace ℝ FullJet := inferInstance
local instance areaFullCoeffJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance areaFullCoeffJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1000000 in
theorem SmoothMetricBox.coefficient_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ j : I, ∀ x ∈ closedBall (o q) δ,
      ‖roughCLM (g (b,q)) 1 j x‖ ≤ M ∧
      ∀ z ∈ closedBall (o q) δ,
        ‖roughCLM (g (b,q)) 1 j x - roughCLM (g (b,q)) 1 j z‖ ≤ M * dist x z := by
  choose A pos val _ space using fun j : I =>
    cylinder_bound (F:=fun w : (ℝ × X) × E => roughCLM (g w.1) 1 j w.2) h.compact h.centers
      (fun w hw => (roughCLM_parametric_c2 (m:=g) (h.smooth w hw)
        (h.nonsingular w hw) j).of_le (by norm_num))
  obtain ⟨M,upper⟩ := (Set.finite_range A).bddAbove
  have up (j : I) : A j ≤ M := upper (Set.mem_range_self j)
  refine ⟨M,(pos 0).trans_le (up 0),?_⟩
  intro q hq b hb j x hx
  refine ⟨(val j ((b,q),x) ⟨hb,hq,hx⟩).trans (up j),?_⟩
  intro z hz
  exact (space j q hq b hb x hx z hz).trans (mul_le_mul_of_nonneg_right (up j) dist_nonneg)

set_option maxHeartbeats 1000000 in
theorem area_coefficients {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ b ∈ closedBall (1:ℝ) (1/2), ∀ y j,
      (∀ x ∈ closedBall (p y).center (δ/2), ‖roughCLM (areaPath P p b y) 1 j x‖ ≤ M) ∧
      (∀ x ∈ closedBall (p y).center (δ/2), ∀ z ∈ closedBall (p y).center (δ/2),
        ‖roughCLM (areaPath P p b y) 1 j x - roughCLM (areaPath P p b y) 1 j z‖ ≤
          M * dist x z ^ α) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  obtain ⟨M,hm,bound⟩ := (box hd le).coefficient_bound
  refine ⟨min ε capScaleThreshold,M,lt_min he capScaleThreshold_pos,hm,?_⟩
  intro P p small valid b hit y j
  have ps : SmallScale P ε := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have cs : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  have est := bound (areaLabel P (p y)) (areaLabel_mem ps (valid y)) b hit j
  rw [areaLabel_center] at est
  have eq (x : E) (hx : x ∈ closedBall (p y).center (δ/2)) :
      roughCLM (areaPath P p b y) 1 j x =
        roughCLM (areaProfile (b,areaLabel P (p y))) 1 j x := by
    apply roughCLM_germ
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with w hw
    exact (areaPath_eq cs valid le hit y hw).symm
  have incl := closedBall_subset_closedBall (x:=(p y).center) (half_lt_self hd).le
  constructor
  · intro x hx
    rw [eq x hx]
    exact (est x (incl hx)).1
  · intro x hx z hz
    rw [eq x hx,eq z hz]
    have size : dist x z ≤ 1 := by
      linarith [dist_triangle_right x z (p y).center,mem_closedBall.mp hx,mem_closedBall.mp hz]
    have pw : dist x z ≤ dist x z ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
    exact ((est x (incl hx)).2 z (incl hz)).trans (mul_le_mul_of_nonneg_left pw hm.le)

end Ricci5.Kummer.RealGeometry

