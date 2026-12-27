import Ricci5.KummerCapRealBackground
import Ricci5.KummerCapPhysicalForce
import Ricci5.MetricMovingError

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Measure the correction to the compact Kummer background in rescaled
coordinates. No limiting matrix or converging jets are part of the data. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup

variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {ν r : ℝ}
  {m : ℕ → Bool → R → Mat} {e : ℕ → ℝ}

def correction (P : BackgroundScale) (r : ℝ) (m : R → Mat) : R → Mat :=
  rescale P (fun y => m y - r • background P y)

def SmallCorrection (P : ℕ → BackgroundScale) (r : ℝ) (m : ℕ → Bool → R → Mat) : Prop :=
  ∀ i (K : Set R), IsCompact K → ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ y ∈ K, JetBoundAt y (correction (P n) r (m n i)) (c n)

theorem background_small (P : ℕ → BackgroundScale) (r : ℝ) :
    SmallCorrection P r (fun n _ x => r • background (P n) x) := by
  intro i K hk
  refine ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun n y _ => ?_⟩
  have eq : correction (P n) r (fun x => r • background (P n) x) = fun _ => 0 := by
    funext x
    ext j k
    simp [correction,rescale,metric,congruence]
  rw [eq]
  refine ⟨fun j k => contDiffAt_const,fun op j k => ?_⟩
  have dz (l : Fin 4) : partialDeriv (fun _ : R => 0) l = fun _ => 0 :=
    funext fun _ => partialDeriv_const _ _ _
  cases op <;> simp [SpatialJet.eval,dz]

theorem split (Q : BackgroundScale) (r : ℝ) (m : R → Mat) (x : R) :
    rescale Q m x = r • rescale Q (background Q) x + correction Q r m x := by
  ext j k
  simp only [correction,rescale,metric,congruence,Matrix.of_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem SmallCorrection.metric (small : SmallCorrection P r m)
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (i : Bool) (x : ℕ → R) (p : R) (hx : Tendsto x atTop (𝓝 p)) :
    MetricTwoJetLimit atTop x p (fun n => rescale (P n) (m n i)) (scaledCap r) := by
  obtain ⟨c,hc,H⟩ := small i _ (isCompact_closedBall p 1)
  refine MetricTwoJetLimit.of_moving_error (e:=fun n => correction (P n) r (m n i)) hx ?_ ?_ ?_ hc
  · intro j k
    exact contDiff_const.mul ((gram_smooth one_pos j k).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)))
  · filter_upwards [background_eventually hS hx] with n hn
    filter_upwards [hn] with y hy
    rw [split (P n) r (m n i),hy]
    rfl
  · filter_upwards [H,hx.eventually (Metric.closedBall_mem_nhds p one_pos)] with n hn near
    exact hn _ near

theorem data (hν : 0<ν) (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (small : SmallCorrection P r m)
    (reg : ∀ i, TailC2Bounds (fun n => realCap (P n) (-ν) (u n) (b n) i))
    (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, ForcingBound (P n) ν (u n) (b n) (m n) (e n)) :
    CapRoughData P (-ν) u b r (fun n i => rescale (P n) (m n i)) :=
  ⟨reg,small.metric hS,residual hν ha he hf⟩

end CapBlowup

end Ricci5.Kummer.Concentration
