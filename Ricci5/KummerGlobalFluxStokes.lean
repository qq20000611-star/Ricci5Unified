import Ricci5.KummerFluxLocalization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The global divergence theorem for canonical-volume flux and the scalar
compatibility condition for the volume of a marked triple. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates

theorem fluxTest_sum_one (P : BackgroundScale) (V : RealFlux)
    {ι : Type*} [Fintype ι] {f : ι → Resolved → ℝ}
    (hf : ∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (f i)) (one : ∀ x, ∑ i, f i x = 1)
    (y : Resolved) : (∑ i, fluxTest P (f i) V y) = 0 := by
  let F := P.frame y
  have eq : (fun x => ∑ i, inCoordinates F (f i) x) = fun _ => (1:ℝ) :=
    funext fun _ => one _
  have d := congrArg (fun g : C2 → ℝ =>
    fderiv ℝ g F.parameter.val (realFrame F (V y))) eq
  rw [fderiv_fun_sum (fun i _ => (smooth_inCoordinates (hf i) F).differentiableAt (by simp)),
    _root_.sum_apply] at d
  simp only [fderiv_fun_const] at d
  exact d

theorem integral_flat_divergence (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} (hd : IsFlatDivergence V d) : (∫ y, d y ∂flatMeasure) = 0 := by
  classical
  let F := P.frame
  let U (x : Resolved) := (F x).chart.source
  have opn (x : Resolved) : IsOpen (U x) := (F x).chart.open_source
  have cover : (Set.univ : Set Resolved) ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,(F x).in_source⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U opn cover
  have cov : (Set.univ : Set Resolved) ⊆ ⋃ i : s, U i := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨ρ,subord⟩ := SmoothPartitionOfUnity.exists_isSubordinate realModel isClosed_univ
    (fun i : s => U i) (fun i => opn i) cov
  let f (i : s) := (ρ i : Resolved → ℝ)
  have hf (i : s) : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (f i) := (ρ i).contMDiff
  have one (z) : ∑ i : s, f i z = 1 := by
    simpa [finsum_eq_sum_of_fintype,f] using ρ.sum_eq_one (mem_univ z)
  have part (z) : d z = ∑ i : s, weightedDiv P (f i) V d z := by
    unfold weightedDiv
    rw [Finset.sum_add_distrib,fluxTest_sum_one P V hf one,←Finset.sum_mul,one,one_mul,zero_add]
  have hi (i : s) : Integrable (weightedDiv P (f i) V d) flatMeasure :=
    (divergence_continuous (cutFlux_smooth hV (hf i)) (cutFlux_product P hV hd (hf i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have vanish (i : s) : (∫ y, weightedDiv P (f i) V d y ∂flatMeasure) = 0 :=
    integral_weightedDiv_chart P hV hd (hf i) (F i) (subord i)
  calc
    _ = ∫ z, ∑ i : s, weightedDiv P (f i) V d z ∂flatMeasure :=
      integral_congr_ae (Eventually.of_forall part)
    _ = _ := by rw [integral_finsetSum _ (fun i _ => hi i)]; simp [vanish]

/-- The vector flux V is expressed relative to flat volume, so it already
includes the marked volume factor. The sign is the one for the codifferential. -/
def ScalarEquation (M : IndependentMarking) (V : RealFlux) (f : Resolved → ℝ) (c : ℝ) : Prop :=
  IsFlatDivergence V (fun y => (c - f y) * M.volumeFactor y)

theorem scalar_augmented_unique (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {V : RealFlux} (hV : SmoothFlux V)
    {f : Resolved → ℝ} {c : ℝ} (eq : M.ScalarEquation V f c) :
    Integrable (fun y => f y * M.volumeFactor y) flatMeasure ∧ c = M.scalarCoeff f := by
  have hi : Integrable (fun y => (c-f y) * M.volumeFactor y) flatMeasure :=
    (divergence_continuous hV eq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fun y => f y * M.volumeFactor y) flatMeasure := by
    convert (((M.total_volume h).1.const_mul c).sub hi) using 1
    funext y
    simp only [Pi.sub_apply]
    ring
  refine ⟨hf,(M.scalar_unique h hp hf c).mp ?_⟩
  have hz := integral_flat_divergence M.atlas hV eq
  rw [show (fun y => (f y - c)*M.volumeFactor y) = fun y => -((c-f y)*M.volumeFactor y) from
    funext fun _ => by ring,integral_neg,hz,neg_zero]


theorem flux_integration_by_parts (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V)
    {d : Resolved → ℝ} (hd : IsFlatDivergence V d) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) :
    (∫ y, fluxTest P f V y ∂flatMeasure) = - ∫ y, f y * d y ∂flatMeasure := by
  have hcut : IsFlatDivergence (cutFlux V f) (weightedDiv P f V d) := cutFlux_product P hV hd hf
  have zero := integral_flat_divergence P (cutFlux_smooth hV hf) hcut
  have h₁ : Integrable (weightedDiv P f V d) flatMeasure := (divergence_continuous (cutFlux_smooth hV hf) hcut).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun y => f y * d y) flatMeasure := (hf.continuous.mul (divergence_continuous hV hd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have eq : fluxTest P f V = fun y => weightedDiv P f V d y - f y * d y := by
    funext y; simp [weightedDiv]
  rw [eq,integral_sub h₁ h₂,zero,zero_sub]

theorem scalar_homogeneous (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {V : RealFlux} (hV : SmoothFlux V)
    {c : ℝ} (eq : M.ScalarEquation V 0 c) : c = 0 := by
  rw [(M.scalar_augmented_unique h hp hV eq).2]
  simp [scalarCoeff]

/-- Exact elimination of the four constants in the two differential equations.
V may be any smooth flux, in particular a metric dual multiplied by volume. -/
theorem augmented_split_iff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8)
    {V : RealFlux} (hV : SmoothFlux V) {a : RealCovector} (ha : SmoothCovector a)
    (f : Resolved → ℝ) (g : Resolved → Period) (c : ℝ) (v : Period) :
    (M.ScalarEquation V f c ∧ M.pairedDerivative a + M.basisTerm v = g) ↔
      c = M.scalarCoeff f ∧ v = harmonicCoeff p g ∧
      IsFlatDivergence V (fun y => (M.scalarCoeff f - f y) * M.volumeFactor y) ∧
      M.pairedDerivative a = M.removeMoments p g := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have ec := (M.scalar_augmented_unique h hp hV h₁).2
    obtain ⟨ev,ep⟩ := M.paired_augmented_unique h hp ha h₂
    exact ⟨ec,ev,ec ▸ h₁,ep⟩
  · rintro ⟨rfl,rfl,hd,ep⟩
    exact ⟨hd,by rw [ep,removeMoments,sub_add_cancel]⟩

end Ricci5.Kummer.Forms.IndependentMarking
