import Ricci5.KummerOrbitBalanceFamily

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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {v : OrbitSeq}

/-- Smooth exact approximants with uniformly bounded positive projections. -/
structure RowBounded (M : IndependentMarking) (v : OrbitSeq) : Prop where
  frames : AllFrames v
  bound : ∃ L : ℝ, ∀ n y, M.tripleRowEnergy (v n).val y ≤ L

def projectedRows (M : IndependentMarking) (v : OrbitSeq) (y : Resolved) (i : Fin 3) : Period :=
  let F := M.atlas.frame y
  M.pairRows F.index F.parameter.val (M.atlasLimit v y i)

def projectedSquare (M : IndependentMarking) (v : OrbitSeq) (y : Resolved) :=
  ∑ i, rowSquare (M.projectedRows v y i)

def variationDensity (M : IndependentMarking) (v : OrbitSeq) (y : Resolved) :=
  M.frameDensity y (M.atlasLimit v y)

theorem RowBounded.projected (h : RowBounded M v) (y : Resolved) :
    Tendsto (fun n => M.tripleRowEnergy (v n).val y) atTop (𝓝 (M.projectedSquare v y)) := by
  let _ := two_finite
  let F := M.atlas.frame y
  have l (i) : Tendsto (fun n => M.pairedDerivative ((v n).val i) y)
      atTop (𝓝 (M.projectedRows v y i)) :=
    ((M.pairRows F.index F.parameter.val).continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.mp (h.frames F).limit i)
  unfold tripleRowEnergy projectedSquare rowEnergy rowSquare dotProduct
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp (l i) j).mul (tendsto_pi_nhds.mp (l i) j)

theorem RowBounded.integral (h : RowBounded M v) (r : M.Realizes p s) (d : M.densityClose) :
    Integrable (M.projectedSquare v) flatMeasure ∧
    Integrable (M.variationDensity v) flatMeasure ∧
    (∫ y, M.variationDensity v y ∂flatMeasure) ≤
      4 * ∫ y, M.projectedSquare v y ∂flatMeasure := by
  let R := fun n => M.tripleRowEnergy (v n).val
  let E := fun n => M.tripleEnergy (v n).val
  have ri (n) : Integrable (R n) flatMeasure := integrable_finsetSum _ fun i _ =>
    (M.rowEnergy_cont ((v n).property i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ei (n) : Integrable (E n) flatMeasure := integrable_finsetSum _ fun i _ =>
    (M.exactEnergy_integral r ((v n).property i)).1
  have le (n) : (∫ y, E n y ∂flatMeasure) ≤ 4 * ∫ y, R n y ∂flatMeasure := by
    unfold E R tripleEnergy tripleRowEnergy
    rw [integral_finsetSum _ (fun i _ => (M.exactEnergy_integral r ((v n).property i)).1),
      integral_finsetSum _ (fun i _ => (M.rowEnergy_cont ((v n).property i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => M.exactEnergy_le_rows r d ((v n).property i)
  obtain ⟨L,bd⟩ := h.bound
  have rn (n y) : 0 ≤ R n y := by
    unfold R tripleRowEnergy rowEnergy dotProduct
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have rb (n y) : ‖R n y‖ ≤ L := by
    rw [Real.norm_of_nonneg (rn n y)]
    exact bd n y
  have sm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (ri n).aestronglyMeasurable)
    (Eventually.of_forall h.projected)
  have lim := tendsto_integral_of_dominated_convergence (fun _ => L)
    (fun n => (ri n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (rb n)) (Eventually.of_forall h.projected)
  have c (y) : Tendsto (fun n => E n y) atTop (𝓝 (M.variationDensity v y)) :=
    ((M.frameDensity_cont y).tendsto _).comp (h.frames (M.atlas.frame y)).limit
  have aux (D : ℝ) (hd : 4 * (∫ y, M.projectedSquare v y ∂flatMeasure) < D) :
      Integrable (M.variationDensity v) flatMeasure ∧
      (∫ y, M.variationDensity v y ∂flatMeasure) ≤ D := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((lim.const_mul 4).eventually (gt_mem_nhds hd))
    exact (energy_fatou (f:=fun n => E (n+N)) (fun _ => ei _)
      (fun _ _ => M.tripleEnergy_nonneg r _ _)
      (Eventually.of_forall fun y => (c y).comp (tendsto_add_atTop_nat N))
      (fun n => (le _).trans (hN _ (Nat.le_add_left N n)).le)).2
  refine ⟨(integrable_const L).mono' sm (Eventually.of_forall fun y =>
    le_of_tendsto (h.projected y).norm (Eventually.of_forall fun n => rb n y)),
    (aux _ (lt_add_one _)).1,?_⟩
  by_contra! hlt
  obtain ⟨D,hD,hupper⟩ := exists_between hlt
  exact hupper.not_ge (aux D hD).2

end Ricci5.Kummer.Forms.IndependentMarking
