import Ricci5.KummerLocalMetricHessian
import Ricci5.KummerMovingPositive

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Metric tests on one chart follow from convergence of the two-jets
and a Hölder bound on the highest derivatives. The only positivity
hypothesis on the moving metrics is tested at moving chart points. -/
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

variable {Ω : Set E} {g : ℕ → MetricField} {G : MetricField}

theorem regular_ball (hp : MovingPositive p g) :
    ∃ s : ℝ, 0<s ∧ ∀ᶠ n in atTop, ∀ x∈closedBall p s, ∀ᶠ y in 𝓝 x, (g n y).PosDef := by
  obtain ⟨t,_,ht,_,pos⟩ := common_ball (p:=p) (P:=fun n y _ => (g n y).PosDef) hp
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [pos] with n hn
  intro x hx
  have ball : ball p t ∈ 𝓝 x :=
    isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self ht) hx)
  exact Filter.eventually_of_mem ball (fun _ hy => hn _ (ball_subset_closedBall hy))

theorem LocalHessians.charts (h : LocalHessians Ω α g) (ha : 0≤α) (hb : α≤1)
    (positive : ∀ p∈Ω, (G p).PosDef)
    (lim : ∀ p∈Ω, MovingJets p g G) (hp : ∀ p∈Ω, MovingPositive p g) :
    MetricCharts Ω α g := by
  intro o ho
  obtain ⟨s,hs,P⟩ := regular_ball (hp o ho)
  obtain ⟨t,L,ht,hL,B⟩ := lower_bounds (lim o ho) (positive o ho)
  obtain ⟨d,K,hd,_,H⟩ := h o ho
  let r := min (min s t) (min d (1/2))
  have hr : 0<r := lt_min (lt_min hs ht) (lt_min hd (by norm_num))
  have rs : r≤s := (min_le_left _ _).trans (min_le_left _ _)
  have rt : r≤t := (min_le_left _ _).trans (min_le_right _ _)
  have rd : r≤d := (min_le_right _ _).trans (min_le_left _ _)
  have half : r≤1/2 := (min_le_right _ _).trans (min_le_right _ _)
  let M := max (4*L) K
  refine ⟨r,max M (max (gammaSize M) (derivSize M)),hr,?_⟩
  filter_upwards [P,B,H] with n pn bn hn
  have inc : closedBall o r ⊆ closedBall o d := closedBall_subset_closedBall rd
  have reg : ∀ x∈closedBall o r, RegularAt (g n) x := fun x hx =>
    ⟨pn _ (closedBall_subset_closedBall rs hx),hn.1 _ (inc hx)⟩
  have b : EntryBoxes (g n) (closedBall o r) r α M :=
    entry_boxes (K:=K) ha hb hr half hL (fun _ hx => bn _ (closedBall_subset_closedBall rt hx))
      (fun i j k a x hx y hy => hn.2 i j k a x (inc hx) y (inc hy))
  exact ⟨reg,b.connection hr.le reg⟩

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
