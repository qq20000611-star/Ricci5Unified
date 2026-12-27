import Ricci5.KummerOrbitEnergy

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



theorem zero_moment_limit {f : ℕ → Resolved → ℝ} {v b : Resolved → ℝ}
    (hc : ∀ n, Continuous (f n)) (hz : ∀ n, (∫ y, f n y ∂flatMeasure) = 0)
    (hb : Integrable b flatMeasure) (hd : ∀ n y, |f n y| ≤ b y)
    (hl : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => f n y) atTop (𝓝 (v y))) :
    Integrable v flatMeasure ∧ (∫ y, v y ∂flatMeasure) = 0 := by
  have hm (n) : AEStronglyMeasurable (f n) flatMeasure := (hc n).aestronglyMeasurable
  have h (n) : ∀ᵐ y ∂flatMeasure, ‖f n y‖ ≤ b y := Eventually.of_forall fun y => hd n y
  constructor
  · apply hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl)
    filter_upwards [hl] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun n => hd n y)
  · have e := tendsto_integral_of_dominated_convergence b hm hb h hl
    simp_rw [hz] at e
    exact tendsto_nhds_unique e tendsto_const_nhds

def WeakFrameClosed (M : IndependentMarking) (X : Resolved → Fin 3 → Two) : Prop :=
  ∀ (i : Fin 3) (w : RealCovector), SmoothCovector w →
    let f := fun y => let F := M.atlas.frame y
                      framePair F (X y i) (exactTest w F.index F.parameter.val)
    Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) = 0

def FrameMoments (M : IndependentMarking) (X : Resolved → Fin 3 → Two) : Prop :=
  ∀ (i j : Fin 3),
    let f := fun y => let F := M.atlas.frame y
                      framePair F (X y i) (M.markedTest (component j) F.index F.parameter.val)
    Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) = 0

theorem frame_stokes (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose)
    {a K : ℝ} (ha : 0 < a) (u : ℕ → SmoothPotentialTriple)
    (stay : ∀ n, M.WeightedEnergyBall a K (u n)) (X : Resolved → Fin 3 → Two)
    (hu : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => frameExact (u n) (M.atlas.frame y)) atTop (𝓝 (X y))) :
    M.WeakFrameClosed X ∧ M.FrameMoments X := by
  let t := (K * gain a)^2
  have bp (n y i) : M.exactEnergy ((u n).val i) y ≤ t :=
    (Finset.single_le_sum (f:=fun j => M.exactEnergy ((u n).val j) y)
      (fun j _ => M.exactEnergy_nonneg h _ _) (Finset.mem_univ i)).trans
        ((stay n).uniform h ha y)
  constructor
  · intro i w hw
    let f (n) := M.testMoment ((u n).val i) (exactTest w)
    apply zero_moment_limit (f:=f) (fun n => M.testMoment_continuous ((u n).property i) (M.exact_regular hw))
      (fun n => M.integral_exact_pair ((u n).property i) hw)
      ((integrable_const t).add (M.exactEnergy_integral h hw).1)
    · intro n y
      change |M.testMoment ((u n).val i) (exactTest w) y| ≤ t + M.exactEnergy w y
      have z := (M.exact_pair_cauchy h ((u n).val i) w y).trans
        (mul_le_mul_of_nonneg_right (bp n y i) (M.exactEnergy_nonneg h w y))
      apply le_of_sq_le_sq _ (add_nonneg (sq_nonneg _) (M.exactEnergy_nonneg h _ _))
      rw [sq_abs]
      nlinarith only [z,sq_nonneg (t - M.exactEnergy w y),sq_nonneg (t + M.exactEnergy w y)]
    · filter_upwards [hu] with y hy
      exact framePair_limit (M.atlas.frame y) (tendsto_pi_nhds.mp hy i) tendsto_const_nhds
  · intro i j
    let f (n) := M.wedgeMoment ((u n).val i) (component j)
    apply zero_moment_limit (f:=f)
      (fun n => M.wedgeMoment_continuous ((u n).property i) (e:=component j) rfl)
      (fun n => M.integral_wedgeMoment ((u n).property i) rfl)
      (integrable_const (Real.sqrt t))
    · intro n y
      let w := M.pairedDerivative ((u n).val i) y
      have le : w j * w j ≤ M.rowEnergy ((u n).val i) y :=
        Finset.single_le_sum (f:=fun k => w k * w k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,sq]
      exact le.trans (((M.energy_window h _ y (det y) le_rfl).1.trans
        (le_add_of_nonneg_right (M.energy_signs h _ _).2)).trans (bp n y i))
    · filter_upwards [hu] with y hy
      exact framePair_limit (M.atlas.frame y) (tendsto_pi_nhds.mp hy i) tendsto_const_nhds

end Ricci5.Kummer.Forms.IndependentMarking
