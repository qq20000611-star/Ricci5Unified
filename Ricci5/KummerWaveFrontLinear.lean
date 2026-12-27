import Ricci5.KummerMomentFlowInsert
import Ricci5.KummerMomentFlowPick

/-! # Joint jet convergence in operator norm -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} {j : J}

theorem linear {B X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {A : Type} [Fintype A]
    (a : Kummer.Residual.Frame X A) {u : I → X →L[ℝ] B} {w : X →L[ℝ] B}
    (k : ∀ i, Tendsto (fun n => u n (a.e i)) d (𝓝 (w (a.e i)))) :
    Tendsto u d (𝓝 w) := by
  let f (v : A → B) := ∑ i, (a.l i).smulRight (v i)
  have s : Continuous f := continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ X B (a.l i)).continuous.comp (continuous_apply i)
  have j (b : X →L[ℝ] B) : f (fun i => b (a.e i)) = b := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [f,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      map_sum,map_smul] using congrArg b (a.expand x)
  have b : Tendsto (fun n i => u n (a.e i)) d (𝓝 (fun i => w (a.e i))) :=
    tendsto_pi_nhds.mpr k
  have h := (s.tendsto _).comp b
  simpa only [Function.comp_def,j] using h

theorem bundle {u : I → Fibre} {w : Fibre}
    (k : ∀ j, Tendsto (fun i => u i j) d (𝓝 (w j))) :
    Tendsto (fun i => build (u i)) d (𝓝 (build w)) := by
  apply linear (Spatial.standard 5)
  intro i
  apply linear (Spatial.standard 5)
  intro j
  change Tendsto (fun n => build (u n) (unit i) (unit j)) d (𝓝 (build w (unit i) (unit j)))
  simp only [build_unit]
  exact k _

theorem at_point (m : z ∈ slab T) {u : I → Field} {w : Field}
    (k : Upgrade.Converges d T u w z) : Tendsto (fun i => u i z) d (𝓝 (w z)) := by
  unfold Upgrade.Converges at k
  have b : Tendsto (fun i : I => (i,z)) d (Upgrade.joint d T z) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin m)
  exact k.comp b

end Ricci5.WaveFront
