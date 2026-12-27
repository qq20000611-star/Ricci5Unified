import Ricci5.KummerMixedScalar
import Ricci5.KummerCylinderControl
import Ricci5.KummerAreaCoeffJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compact coefficient bounds after an arbitrary scalar
reparametrisation with bounded derivatives. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Spatial
local notation "∞" => (⊤ : ℕ∞)
set_option synthInstance.maxSize 8192
local instance mrJet1 : NormedAddCommGroup FullJet := inferInstance
local instance mrJet2 : NormedSpace ℝ FullJet := inferInstance
local instance mrJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance mrJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

theorem finite_order_majorant (D : ℕ → ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i ≤ n, D i ≤ M := by
  obtain ⟨M,upper⟩ := ((Set.finite_Iic n).image D).bddAbove
  exact ⟨max 1 M,one_pos.trans_le (le_max_left _ _),fun i hi =>
    (upper (Set.mem_image_of_mem D hi)).trans (le_max_right _ _)⟩

set_option maxHeartbeats 2600000 in
theorem SmoothMetricBox.mixed_rows {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set Z} {o : Z → E} {t ρ δ α B : ℝ} {g : (ℝ × Z) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) (hd : 0 < δ) (le : δ ≤ 1/2)
    (ha : 0 < α) (hb : α < 1) (bn : 0 ≤ B) (k n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S,
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c : X → ℝ},
        c u ∈ closedBall t ρ → ContDiffAt ℝ ∞ c u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) →
        ∀ j : I, Mixed (closedBall (o q) (δ/2)) α k u n
          (fun x p => roughCLM (g (c p,q)) 1 j x) M := by
  let F (j : I) (z : (ℝ × Z) × E) := roughCLM (g z.1) 1 j z.2
  have sm (j : I) (z) (hz : z ∈ chartCylinder S o t ρ δ) : ContDiffAt ℝ ∞ (F j) z :=
    roughCLM_parametric_smooth (m:=g) (h.smooth z hz) (h.nonsingular z hz) 1 j
  choose A pos val using fun i : ℕ => fun j : I =>
    cylinder_control h.compact h.centers
      (F:=fun z : (ℝ × Z) × E => iteratedDeriv i (fun b => F j ((b,z.1.2),z.2)) z.1.1)
      (t:=t) (ρ:=ρ) (δ:=δ) (fun z hz => cylinder_param_smooth (sm j z hz) i) ha hb le k
  choose D up using fun i => (Set.finite_range (A i)).bddAbove
  obtain ⟨M,mp,upper⟩ := finite_order_majorant D n
  refine ⟨compCost B n*M,mul_pos (compCost_pos bn n) mp,?_⟩
  intro q hq X _ _ u c hit hc b j
  apply mixed_comp (F:=fun x a => roughCLM (g (a,q)) 1 j x) hc b
  · intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with y hy
    exact (sm j ((c u,q),y) ⟨hit,hq,ball_subset_closedBall hy⟩).comp (c u)
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
  intro i hi
  exact (val i j q hq _ hit).mono (closedBall_subset_closedBall (half_lt_self hd).le)
    ((up i (Set.mem_range_self j)).trans (upper i hi))

end Ricci5.Kummer.RealGeometry
