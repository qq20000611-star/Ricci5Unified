import Ricci5.KummerAreaCoeffJets
import Ricci5.KummerJetActionLinear
import Ricci5.KummerAreaIsomorphism

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter derivatives of the local Laplacian applied to the full
jet of a fixed trial field. Only the coefficients vary. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option synthInstance.maxSize 8192
local instance trialJet1 : NormedAddCommGroup FullJet := inferInstance
local instance trialJet2 : NormedSpace ℝ FullJet := inferInstance
local instance trialJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance trialJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ b : ℝ}

def areaTrial (n : ℕ) (b : ℝ) (u : WeightedC2 P p ν α δ) : PatchRows :=
  jetAction P p ν (areaCoeffJet P p n b) (WeightedC2.toForm u)

theorem areaTrial_zero (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4) (hit : b ∈ ball (1:ℝ) (1/2))
    (u : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    areaTrial 0 b u y x =
      roughOne (areaPath P p b y) ((p y).read P ν (WeightedC2.toForm u)) x := by
  funext j
  simp only [areaTrial,jetAction,areaCoeffJet,iteratedDeriv_zero]
  exact area_jet_zero sm valid le hit u y x hx j

theorem areaTrial_deriv (n : ℕ) (u : WeightedC2 P p ν α δ) (y : Resolved) (x : E) (j : I)
    (h : HasDerivAt (fun c => areaCoeffJet P p n c y j x)
      (areaCoeffJet P p (n+1) b y j x) b) :
    HasDerivAt (fun c => areaTrial n c u y x j) (areaTrial (n+1) b u y x j) b := by
  let v := fullJet ((p y).read P ν (WeightedC2.toForm u)) x
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt b h

theorem areaTrial_box {M : ℝ} (hm : 0 ≤ M) (ha : 0 < α) (hb : α < 1)
    (hd : 0 < δ) (le : δ ≤ 1/4) (n : ℕ) (u : WeightedC2 P p ν α δ) (y : Resolved) (j : I)
    (h : ∀ x ∈ closedBall (p y).center (δ/2), ‖areaCoeffJet P p n b y j x‖ ≤ M ∧
      ∀ z ∈ closedBall (p y).center (δ/2),
        ‖areaCoeffJet P p n b y j x - areaCoeffJet P p n b y j z‖ ≤ M * dist x z ^ α) :
    Box (closedBall (p y).center (δ/2)) (δ/2) α
      (fun x => areaTrial n b u y x j) (4*M*‖u‖) := by
  have hs := half_lt_self hd
  have d1 := hs.le.trans (le.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  obtain ⟨g0,g1⟩ := (u.bound.localBound y _ hs).fullJet_holder_bound (half_pos hd) d1 ha hb
  rw [show 4*M*‖u‖ = 2*M*(2*‖u‖) by ring]
  exact jet_product (Z:=FullJet) (a:=areaCoeffJet P p n b y j)
    (g:=fullJet ((p y).read P ν (WeightedC2.toForm u))) (half_pos hd) d1 ha
    (by positivity) hm (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) g0 g1

end Ricci5.Kummer.RealGeometry
