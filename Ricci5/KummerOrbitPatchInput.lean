import Ricci5.KummerOrbitPatchSmoothing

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def patchVolume := 1 + windowHaar.real (closedBall (0:C2) 2)

theorem patchVolume_pos : 0 < patchVolume :=
  add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg

theorem small_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : C2 → V} {D u : ℝ} (dn : 0 ≤ D) (lt : u < 3/2)
    (sm : ∀ x ∈ closedBall (0:C2) 2, ContDiffAt ℝ ∞ B x)
    (bd : ∀ x ∈ closedBall (0:C2) 2, ‖B x‖^2 ≤ D) :
    (∫ x in closedBall (0:C2) u, ‖B x‖^2 ∂windowHaar) ≤ patchVolume*D := by
  have hk := isCompact_closedBall (0:C2) 2
  have bi : IntegrableOn (fun x => ‖B x‖^2) (closedBall (0:C2) 2) windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((sm x hx).continuousAt.norm.pow 2).continuousWithinAt
  refine (setIntegral_mono_set bi (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall (closedBall_subset_closedBall (by linarith : u ≤ 2)))).trans ?_
  refine (setIntegral_mono_on bi (integrableOn_const (C:=D) hk.measure_lt_top.ne)
    hk.measurableSet bd).trans ?_
  rw [setIntegral_const,smul_eq_mul,patchVolume]
  linarith

theorem SmallSource.integral {F : Fin 3 → C2 → Period} {D u E : ℝ} (s : SmallSource F D)
    (dn : 0 ≤ D) (lt : u < 3/2) (le : patchVolume*D ≤ E) :
    SourceJets u F E := fun j l hs ne len =>
  (small_integral dn lt (fun x hx => jet_smooth l (s j x hx).1)
    (fun x hx => (s j x hx).2 l hs ne len)).trans le

def patchIntegral (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] (o : C2)
    (r t : ℝ) (b : SmoothPotentialTriple) :=
  ∫ x in closedBall (0:C2) 2, M.tripleEnergy b.val (i.chart.symm (zoom o r t x)) ∂windowHaar

theorem patch_input {L : Set RowJetData} (hl : IsCompact L) (kn : ∀ z ∈ L, negativeKernel z.1) :
    ∃ G : ℝ, 0 < G ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose →
    ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ}, 0 < r → 0 < t →
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t →
    MapsTo (rowJet (M.scaledRows i o r t)) (closedBall (0:C2) 2) L →
    ∀ (b : SmoothPotentialTriple) (u : ℝ), u < 3/2 →
      (∀ {a k E : ℝ}, 0 < a → M.WeightedEnergyBall a k b → patchVolume*(G*(k*gain a)^2) ≤ E →
        EnergyJets u (chartTriple i o r t b) 0 E) ∧
      (∀ {E : ℝ}, G*M.patchIntegral i o r t b ≤ E → EnergyJets u (chartTriple i o r t b) 0 E) := by
  obtain ⟨G,gp,amp⟩ := scaled_control hl kn
  refine ⟨G,gp,?_⟩
  intro M p s h det i inst o r t hr ht sub rows b u lt
  let K := closedBall (0:C2) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  let B := chartTriple i o r t b
  let D := fun x => M.tripleEnergy b.val (i.chart.symm (zoom o r t x))
  have sm (j) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (rowField B j) x :=
    (scaledExact_regular (b.property j) (show zoom o r t x ∈ i.domain from i.chart_target ▸ (sub hx).1)).1
  have bd (j) (x) (hx : x ∈ K) : ‖rowField B j x‖^2 ≤ G * D x :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (B x) j) 2).trans
      (amp M h det i o hr ht x (sub hx) (rows hx) b)
  constructor
  · intro a k E ap ball le l _ len j
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact (small_integral (by positivity : 0 ≤ G*(k*gain a)^2) lt (sm j)
      (fun x hx => (bd j x hx).trans (mul_le_mul_of_nonneg_left (ball.uniform h ap _) gp.le))).trans le
  intro E le l _ len j
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
  have bi : IntegrableOn (fun x => ‖rowField B j x‖^2) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((sm j x hx).continuousAt.norm.pow 2).continuousWithinAt
  have di : IntegrableOn D K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    exact ((M.total_continuous h b).continuousAt.comp
      ((i.chart.continuousAt_symm (sub hx).1).comp
        (zoom_smooth o r t).continuous.continuousAt)).continuousWithinAt
  refine le_trans ?_ le
  unfold patchIntegral
  rw [←integral_const_mul]
  exact (setIntegral_mono_set bi (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall (closedBall_subset_closedBall (by linarith : u ≤ 2)))).trans
    (setIntegral_mono_on bi (di.const_mul G) hk.measurableSet (bd j))

end Ricci5.Kummer.Forms.IndependentMarking
