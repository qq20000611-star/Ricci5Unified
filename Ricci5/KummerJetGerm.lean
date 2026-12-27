import Ricci5.KummerJetRegularPath
import Ricci5.ShiftedSliceBianchi

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Jet rows only depend on a metric germ. Hence an open-ball
identification of two metric paths transfers the full row estimate,
including derivatives at the endpoints of a smaller closed interval. -/
noncomputable section
open Metric Filter Topology Set
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance germJet1 : NormedAddCommGroup FullJet := inferInstance
local instance germJet2 : NormedSpace ℝ FullJet := inferInstance
local instance germJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance germJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

theorem regularAt_germ {g G : SecondOrder.MetricField} {x : E}
    (h : RegularAt g x) (e : g =ᶠ[𝓝 x] G) : RegularAt G x := by
  constructor
  · filter_upwards [h.positive, e] with y hy he
    rwa [← he]
  · exact fun i j => (h.smooth i j).congr_of_eventuallyEq (entry_germ e.symm i j)

set_option maxHeartbeats 800000 in
theorem roughCLM_germ {g G : SecondOrder.MetricField} {x : E}
    (e : g =ᶠ[𝓝 x] G) (r : ℝ) (j : I) : roughCLM g r j x = roughCLM G r j x := by
  have g' (a b c : I) :
      (fun y => christoffel g y a b c) =ᶠ[𝓝 x] (fun y => christoffel G y a b c) :=
    (eventually_eventually_nhds.mpr e).mono fun _ h => gamma_germ h a b c
  let value (a : I) : FullJet →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj a : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E _)
  let first (i a : I) : FullJet →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : E))).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let grad (m : SecondOrder.MetricField) (i a : I) :=
    first i a - ∑ l, christoffel m x l i a • value l
  let rem (m : SecondOrder.MetricField) (i k : I) :=
    ((∑ l, partialDeriv (fun z => christoffel m z l k j) i x • value l) +
     ∑ l, christoffel m x l k j • first i l) +
    (∑ l, christoffel m x l i k • grad m l j) +
     ∑ l, christoffel m x l i j • grad m k l
  simp only [roughCLM, e.self_of_nhds]
  apply congrArg (_ - ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  apply congrArg ((r * (G x)⁻¹ i k) • ·)
  change rem g i k = rem G i k
  simp only [rem, grad, partial_germ_eq (g' _ _ _), gamma_germ e]

set_option maxHeartbeats 800000 in
theorem LipschitzJetDerivative.congr {p : Resolved → SchauderPatch} {δ t : ℝ}
    {m n : ℝ → ChartMetrics} {d : ℝ → JetRows}
    (h : LipschitzJetDerivative p δ m d t)
    (e : ∀ᶠ b in 𝓝 t, ∀ y, Set.EqOn (m b y) (n b y) (ball (p y).center δ)) :
    LipschitzJetDerivative p δ n d t := by
  intro s hs lt
  obtain ⟨ρ,K,hρ,hK,F⟩ := h s hs lt
  obtain ⟨η,hη,he⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨min ρ (η/2), K, lt_min hρ (half_pos hη), hK, ?_⟩
  intro b hb y j x hx
  obtain ⟨le,small⟩ := le_min_iff.mp (mem_closedBall.mp hb)
  have inside : b ∈ ball t η := mem_ball.mpr (small.trans_lt (half_lt_self hη))
  have germ (a : ℝ) (ha : a ∈ ball t η) : m a y =ᶠ[𝓝 x] n a y :=
    (he ha y).eventuallyEq_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball lt hx))
  obtain ⟨hg,hd,hbnd,osc⟩ := F b (mem_closedBall.mpr le) y j x hx
  refine ⟨regularAt_germ hg (germ b inside), hd.congr_of_eventuallyEq ?_, hbnd, osc⟩
  filter_upwards [isOpen_ball.mem_nhds inside] with a ha
  exact (roughCLM_germ (germ a ha) 1 j).symm

end Ricci5.Kummer.RealGeometry

