import Ricci5.KummerMixedRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The parameter path may depend on a chart. Only the scalar jet
bound must be uniform on the set of labels. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Spatial
local notation "∞" => (⊤ : ℕ∞)

set_option maxHeartbeats 2000000 in
theorem mixed_cylinder {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set Z} {o : Z → E} {t ρ δ α B : ℝ} {F : (ℝ × Z) × E → V}
    (hS : IsCompact S) (ho : Continuous o)
    (sm : ∀ z ∈ chartCylinder S o t ρ δ, ContDiffAt ℝ ∞ F z)
    (hd : 0 < δ) (le : δ ≤ 1/2) (ha : 0 < α) (hb : α < 1) (bn : 0 ≤ B) (k n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S,
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X} {c : X → ℝ},
        c u ∈ closedBall t ρ → ContDiffAt ℝ ∞ c u →
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i c u‖ ≤ B) →
        Mixed (closedBall (o q) (δ/2)) α k u n (fun x p => F ((c p,q),x)) M := by
  choose D pos val using fun i : ℕ =>
    cylinder_control hS ho
      (F:=fun z : (ℝ × Z) × E => iteratedDeriv i (fun b => F ((b,z.1.2),z.2)) z.1.1)
      (t:=t) (ρ:=ρ) (δ:=δ) (fun z hz => cylinder_param_smooth (sm z hz) i) ha hb le k
  obtain ⟨M,mp,up⟩ := finite_order_majorant D n
  refine ⟨compCost B n*M,mul_pos (compCost_pos bn n) mp,?_⟩
  intro q hq X _ _ u c hit hc b
  apply mixed_comp (F:=fun x a => F ((a,q),x)) hc b
  · intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx)] with y hy
    exact (sm ((c u,q),y) ⟨hit,hq,ball_subset_closedBall hy⟩).comp (c u)
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
  intro i hi
  exact (val i q hq _ hit).mono (closedBall_subset_closedBall (half_lt_self hd).le) (up i hi)

end Ricci5.Kummer.RealGeometry
