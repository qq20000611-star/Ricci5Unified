import Ricci5.KummerSlopeModulus
import Ricci5.KummerNearbyVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A sufficient condition for the operator variation theorem in terms
of ordinary one-variable derivatives of the coefficient rows. Two
separate Lipschitz estimates suffice, with no estimate on a mixed
Hölder difference of two difference quotients. -/
noncomputable section
open Metric Filter Topology Set
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance regularJet1 : NormedAddCommGroup FullJet := inferInstance
local instance regularJet2 : NormedSpace ℝ FullJet := inferInstance
local instance regularJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance regularJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

def LipschitzJetDerivative (p : Resolved → SchauderPatch) (δ : ℝ)
    (m : ℝ → ChartMetrics) (d : ℝ → JetRows) (t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < δ → ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
    ∀ b ∈ closedBall t ρ, ∀ y (j : I), ∀ x ∈ closedBall (p y).center s,
      RegularAt (m b y) x ∧
      HasDerivAt (fun a => roughCLM (m a y) 1 j x) (d b y j x) b ∧
      ‖d b y j x - d t y j x‖ ≤ K * dist b t ∧
      ∀ z ∈ closedBall (p y).center s, ‖d b y j x - d b y j z‖ ≤ K * dist x z

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ B K t : ℝ}
    {m : ℝ → ChartMetrics} {d : ℝ → JetRows}

set_option maxHeartbeats 1200000 in
theorem LipschitzJetDerivative.variation (h : LipschitzJetDerivative p δ m d t)
    (ha : 0 < α) (hb : α < 1) : HasJetVariation p α δ m (d t) t := by
  intro s hs lt
  obtain ⟨ρ,L,pos,nn,F⟩ := h s hs lt
  refine ⟨_,slopeModulus_tendsto hb L t,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds t pos)] with a hne close
  have sub := closedBall_subset_closedBall (x:=t) (mem_closedBall.mp close)
  have bound (y : Resolved) (j : I) := slope_modulus_bound
    (f:=fun r x => roughCLM (m r y) 1 j x) (g:=fun r x => d r y j x)
    (S:=closedBall (p y).center s) (t:=t) (a:=a) hne nn ha hb
    (fun b h' x hx => (F b (sub h') y j x hx).2.1)
    (fun b h' x hx => (F b (sub h') y j x hx).2.2.1)
    (fun b h' x hx => (F b (sub h') y j x hx).2.2.2)
  exact ⟨slopeModulus_nonneg _ nn dist_nonneg,
    fun y x hx => (F a close y 0 x hx).1,
    fun y x hx => (F t (mem_closedBall_self pos.le) y 0 x hx).1,
    fun y j => (bound y j).1,fun y j => (bound y j).2⟩

theorem PhysicalSolver.regular_variation (L : PhysicalSolver P ν α δ B)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1) (hk : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ {m : ℝ → ChartMetrics} {d : ℝ → JetRows} {t : ℝ},
      (∀ᶠ a in 𝓝 t, NearbyMetric P L.patch α δ η K (m a) ∧
        DriftCompatible P L.patch ν α δ (m a)) →
      LipschitzJetDerivative L.patch δ m d t →
      ∃ T D, MetricVariation P L.patch ν α δ B m (d t) t T D := by
  obtain ⟨η,hη,H⟩ := L.nearby_variation lo ha hb hd le hk
  exact ⟨η,hη,fun near reg => H near (reg.variation ha hb)⟩

end Ricci5.Kummer.RealGeometry
