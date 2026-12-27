import Ricci5.KummerOrbitExceptionalIndependence

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem LocalModeField.orbit_vanish {Y : Resolved → Two} (loc : M.LocalModeField Y)
    (cl : ∀ v, SmoothCovector v → M.weakOrthogonal Y (exactTest v))
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (ha : 0 < a) (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (j : Fin 3) :
    M.vanishingPair Y (fun y => M.atlasLimit u y j) := by
  obtain ⟨C,cp,bd⟩ := loc.control sol h det
  let f (n : ℕ) := M.modePairing Y (M.atFrame (exactTest ((u n).val j)))
  let v := M.modePairing Y (fun y => M.atlasLimit u y j)
  let B := Real.sqrt (C * (K*gain a)^2)
  have dm (n : ℕ) : ∀ᵐ y ∂flatMeasure, ‖f n y‖ ≤ B := by
    filter_upwards [bd] with y hy
    have t : M.exactEnergy ((u n).val j) y ≤ M.tripleEnergy (u n).val y :=
      Finset.single_le_sum (f:=fun i => M.exactEnergy ((u n).val i) y)
        (fun i _ => M.exactEnergy_nonneg h _ _) (Finset.mem_univ j)
    rw [Real.norm_eq_abs,←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((hy _ ((u n).property j)).trans
      (mul_le_mul_of_nonneg_left (t.trans ((stay n).uniform h ha y)) cp))
  have hm (n) : AEStronglyMeasurable (f n) flatMeasure :=
    (cl _ ((u n).property j)).1.aestronglyMeasurable
  have hz (n) : (∫ y, f n y ∂flatMeasure) = 0 := (cl _ ((u n).property j)).2
  have cv : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => f n y) atTop (𝓝 (v y)) := by
    filter_upwards [sol.energy.convergence] with y hy
    exact framePair_limit (M.atlas.frame y) tendsto_const_nhds (tendsto_pi_nhds.mp hy.1 j)
  have ib : Integrable (fun _ : Resolved => B) flatMeasure := integrable_const _
  refine ⟨ib.mono' (aestronglyMeasurable_of_tendsto_ae _ hm cv) ?_,?_⟩
  · filter_upwards [cv,ae_all_iff.mpr dm] with y hy ey
    exact le_of_tendsto hy.norm (Eventually.of_forall ey)
  · have t := tendsto_integral_of_dominated_convergence _ hm ib dm cv
    simp_rw [hz] at t
    exact tendsto_nhds_unique t tendsto_const_nhds

def markedSeedPair (M : IndependentMarking) (b : Tip) (e : ℍ) :=
  M.modePairing (M.seedField b) (M.atFrame (M.markedTest e))

theorem GlobalModeData.seedMoment_marked (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (ha : 0 < a) (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (b : Tip) (j : Fin 3) :
    Integrable (M.markedSeedPair b (axis (A j))) flatMeasure ∧
    M.seedMoment A u b j = ∫ y, M.markedSeedPair b (axis (A j)) y ∂flatMeasure := by
  obtain ⟨it,z⟩ := (d.seed_local b).orbit_vanish (fun _ hv => M.seed_stokes b hv)
    sol h det ha stay j
  have e : (fun y => M.limitRows A u (M.exceptionalSeed b) y j) =
      M.markedSeedPair b (axis (A j)) + M.modePairing (M.seedField b) (fun y => M.atlasLimit u y j) := by
    funext y
    simp only [limitRows,limitTriple,Pi.add_apply,markedSeedPair,modePairing,seedField,atFrame,atlasLimit]
    rw [framePair_swap,framePair_add,framePair_swap,framePair_swap _ (orbitLimit _ _ _)]
  have i := (sol.seed_continuous b j).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  rw [e] at i
  have l := i.sub it
  rw [add_sub_cancel_right] at l
  refine ⟨l,?_⟩
  unfold seedMoment moment
  rw [e,integral_add' l it,z,add_zero]

end Ricci5.Kummer.Forms.IndependentMarking
