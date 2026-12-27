import Ricci5.KummerBackgroundGeometry

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both affine charts at a marked tip and every regular exterior window
of the actual cutoff background have exact limiting metrics locally. -/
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
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}


theorem exact_limit {Ω : Set E} {g : ℕ → MetricField} {G : MetricField}
    (h : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∀ᶠ n in atTop, ∀ x∈K, g n =ᶠ[𝓝 x] G) : CompactC3 Ω g G := by
  intro K hk sub
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  filter_upwards [h K hk sub] with n hn
  intro x hx
  let H := fun y => g n y - G y
  have e (i j : I) : (fun y => H y i j) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hn x hx] with y he
    simp [H,he]
  have dz (j : I) : partialDeriv (fun _ : E => 0) j = fun _ => 0 :=
    funext fun _ => partialDeriv_const _ _ _
  have step {a : E → ℝ} (ha : a =ᶠ[𝓝 x] fun _ => 0) (j : I) :
      partialDeriv a j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr ha] with z hz
    rw [partial_germ_eq hz,partialDeriv_const]
  refine ⟨⟨fun i j => contDiffAt_const.congr_of_eventuallyEq (e i j),?_⟩,
    ⟨fun i j => contDiffAt_const.congr_of_eventuallyEq (e i j),?_⟩⟩
  · intro op i j
    rw [op.eval_congr (e i j)]
    cases op <;> simp [SpatialJet.eval,dz]
  · intro i j k l u
    have r := (step (step (step (e i j) k) l) u).self_of_nhds
    exact (congrArg (fun z : ℝ => |z|) r).trans_le (by simp)

theorem cap_limit {P : ℕ → BackgroundScale}
    (h : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)) (b : Tip) (i : Bool) :
    CompactC3 univ
      (fun n => CapBlowup.rescale (P n) ((geometry (P n)).cap b i)) (scaledCap 1) := by
  apply exact_limit
  intro K hk _
  filter_upwards [background_on_compact h K hk] with n hn
  intro x hx
  filter_upwards [hn x hx] with y hy
  rw [scaledCap,one_smul]
  exact hy

theorem exterior_limit (P : ℕ → BackgroundScale) :
    CompactC3 Exterior.domain (fun n => (geometry (P n)).flat) (FlatCone.flatMetric 1) :=
  exact_limit (fun _ _ _ => Eventually.of_forall fun _ _ _ => EventuallyEq.rfl)

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
