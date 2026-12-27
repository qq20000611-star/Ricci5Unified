import Ricci5.KummerNeckPoint

/-! # Identification of the zero-turning symbol -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}

open Collar

theorem flat_point (v : Spin) (a : 0 < Outer.radius 0 z) :
    Untwist.point (v,0) z = Horizon.frozen := by
  have h : Twisted.unwind (v,0) = id := by funext q; simp [Twisted.unwind]
  have m : 0 < flatNorm (lateral z.2) := (Survey.lateral_eq z).symm ▸ sq_pos_of_pos a
  have r : Continuous (fun y : E => flatNorm (lateral y)) := by unfold flatNorm lateral; fun_prop
  have u : Twisted.shape ((v,0),0,0) =ᶠ[𝓝 z.2] (fun _ => Horizon.standard) := by
    filter_upwards [r.continuousAt.eventually (lt_mem_nhds m)] with y d
    unfold Twisted.shape Twisted.shell Horizon.standard
    congr 1
    change Collar.pull (Mark.cone (0^2*PeriodFrame.magnitude v) (Twisted.unwind (v,0) (0+lateral y)))
      (fderiv ℝ (Twisted.unwind (v,0)) (0+lateral y)) = _
    rw [h,zero_add,zero_pow (by norm_num : 2 ≠ 0),zero_mul,id_eq,Twisted.cone_zero d]
    rw [fderiv_id]
    exact ContinuousLinearMap.ext fun i => ContinuousLinearMap.ext fun j => rfl
  rw [←Horizon.pair_const z.2]
  unfold Untwist.point Twisted.fixed Horizon.pair
  exact Prod.ext (Horizon.jet_congr u) (congrArg (fun f => (build f).inverse) u.eq_of_nhds)

omit [FlatShape] in
theorem look {F : ℕ → Y → Horizon.State} {v : Horizon.State}
    (h : Tracking.Track p 1 α F (Puncture.mark z) v) :
    Tendsto (fun i => F i (Puncture.mark z)) p (𝓝 v) := by
  have j : Tendsto (fun _ : ℕ => Puncture.mark z) p (𝓝[slab 1] (Puncture.mark z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => Puncture.in_slab _⟩
  exact h.limit.comp (tendsto_id.prodMk j)

end Ricci5.Neck
