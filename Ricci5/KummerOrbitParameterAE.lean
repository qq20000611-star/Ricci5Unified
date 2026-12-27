import Ricci5.KummerOrbitParameterFamily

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


abbrev OrbitSeq := ℕ → SmoothPotentialTriple

def AllFrames (w : OrbitSeq) := ∀ {y : Resolved} (F : SurfaceFrame y), FrameConverges w F

theorem limit_coercivity (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : IndependentMarking}, M.atlas = N.atlas →
      ∀ {a b : OrbitSeq}, AllFrames a → AllFrames b → ∀ i,
      ‖N.atlasLimit b y i - M.atlasLimit a y i‖^2 ≤ C * M.LimitGap N a b y := by
  obtain ⟨C,cp,bd⟩ := M.frame_coercivity h y
  refine ⟨C,cp,?_⟩
  intro N eq a b ha hb i
  have l := (ha (M.atlas.frame y)).limit
  have r := (hb (M.atlas.frame y)).limit
  unfold LimitGap atlasLimit
  rw [←eq]
  apply le_of_tendsto_of_tendsto
    (((tendsto_pi_nhds.mp r i).sub (tendsto_pi_nhds.mp l i)).norm.pow 2)
    (((M.frameDensity_cont y).continuousAt.tendsto.comp (r.sub l)).const_mul C)
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, M.frameDensity_sub]
    exact bd _ _ _

theorem gap_ae_subseq {f : ℕ → Resolved → ℝ}
    (hi : ∀ n, Integrable (f n) flatMeasure) (hn : ∀ n, ∀ᵐ y ∂flatMeasure, 0 ≤ f n y)
    (cv : Tendsto (fun n => ∫ y, f n y ∂flatMeasure) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂flatMeasure,
      Tendsto (fun n => f (φ n) y) atTop (𝓝 0) := by
  have lim : TendstoInMeasure flatMeasure f atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    have eq (n) : eLpNorm (f n - 0) 1 flatMeasure =
        ENNReal.ofReal (∫ y, f n y ∂flatMeasure) := by
      rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,←ofReal_integral_norm_eq_lintegral_enorm (hi n)]
      exact congrArg ENNReal.ofReal (integral_congr_ae ((hn n).mono fun y hy =>
        Real.norm_of_nonneg hy))
      exact (hi n).aestronglyMeasurable
    simp_rw [eq]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp cv
  exact lim.exists_seq_tendsto_ae

variable {M : Labels → IndependentMarking}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
  {u : Labels} {v : ℕ → Labels}

theorem EnergyLipschitz.subsequence (e : EnergyLipschitz M T S) (hu : u ∈ S)
    (hv : ∀ n, v n ∈ S) (cv : Tendsto v atTop (𝓝 u))
    (atlas : ∀ n, (M u).atlas = (M (v n)).atlas)
    {p : Labels} {s : Tip → Bool} (h : (M u).Realizes p s)
    (all : ∀ w ∈ S, AllFrames (correctionOrbit T w)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂flatMeasure,
      Tendsto (fun n => (M (v (φ n))).atlasLimit (correctionOrbit T (v (φ n))) y)
        atTop (𝓝 ((M u).atlasLimit (correctionOrbit T u) y)) := by
  obtain ⟨D,dp,b⟩ := e
  let f := fun n => (M u).LimitGap (M (v n)) (correctionOrbit T u) (correctionOrbit T (v n))
  have nn (n) : ∀ᵐ y ∂flatMeasure, 0 ≤ f n y := (b u hu _ (hv n)).2.1
  have hi (n) : Integrable (f n) flatMeasure := (b u hu _ (hv n)).2.2.1
  have lim : Tendsto (fun n => ∫ y, f n y ∂flatMeasure) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg_of_ae (nn n))
      (fun n => (b u hu _ (hv n)).2.2.2)
    simpa using (((tendsto_const_nhds (x:=u)).sub cv).norm.pow 2).const_mul D
  obtain ⟨φ,mono,ae⟩ := gap_ae_subseq hi nn lim
  refine ⟨φ,mono,?_⟩
  filter_upwards [ae] with y hy
  obtain ⟨C,_,bd⟩ := (M u).limit_coercivity h y
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => Real.le_sqrt_of_sq_le (bd (atlas (φ n)) (all u hu) (all _ (hv (φ n))) i))
  simpa [f] using (hy.const_mul C).sqrt

end Ricci5.Kummer.Forms.IndependentMarking
