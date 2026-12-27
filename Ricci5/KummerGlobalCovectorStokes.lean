import Ricci5.KummerLocalCovectorStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global Stokes cancellation for the independently marked closed triple.
No support or zero-moment hypothesis on the covector is required. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)

theorem cut_test_add (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (e : WedgeTest) {f g : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ g) (y : Resolved) :
    M.testMoment (cutCov (fun z => f z + g z) a) e y =
      M.testMoment (cutCov f a) e y + M.testMoment (cutCov g a) e y := by
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let b := covChart (cutCov f a) F.index
  let c := covChart (cutCov g a) F.index
  have hb : DifferentiableAt ℝ b F.parameter.val :=
    (cutCov_smooth hf ha F).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ c F.parameter.val :=
    (cutCov_smooth hg ha F).differentiableAt (by simp)
  have add : covChart (cutCov (fun z => f z + g z) a) F.index = b + c := by
    funext x
    simp only [b,c,Pi.add_apply,cutCov_eval,add_smul]
  have d : dOne (b+c) F.parameter.val = dOne b F.parameter.val + dOne c F.parameter.val := by
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,ContinuousAlternatingMap.add_apply,dOne_apply (hb.add hc),dOne_apply hb,dOne_apply hc,
      fderiv_add hb hc]
    simp
    ring
  change testCoordinate _ _ F.index F.parameter.val =
    testCoordinate _ _ F.index F.parameter.val + testCoordinate _ _ F.index F.parameter.val
  unfold testCoordinate
  rw [add,d,←add_div]
  congr 1
  unfold b c
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
  ring

theorem cut_test_sum (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (e : WedgeTest) {ι : Type*} (s : Finset ι) (f : ι → Resolved → ℝ)
    (hf : ∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (f i)) (y : Resolved) :
    M.testMoment (cutCov (fun z => ∑ i ∈ s, f i z) a) e y =
      ∑ i ∈ s, M.testMoment (cutCov (f i) a) e y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact M.testMoment_cut_zero e a (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have smooth : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun z => ∑ j ∈ s, f j z) :=
      ContMDiff.sum (fun j _ => hf j)
    rw [M.cut_test_add ha e (hf i) smooth,ih]

theorem integral_testMoment (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : WedgeTest} (he : M.RegularTest e) (hz : ChartCancellation e) : (∫ y, M.testMoment a e y ∂flatMeasure) = 0 := by
  classical
  let F := M.atlas.frame
  let U (x : Resolved) := (F x).chart.source ∩ (F x).index.active M.atlas.S
  have opn (x : Resolved) : IsOpen (U x) := (F x).chart.open_source.inter ((F x).index.active_open _)
  have cover : (Set.univ : Set Resolved) ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,(F x).in_source,M.atlas.frame_active x⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U opn cover
  have cov : (Set.univ : Set Resolved) ⊆ ⋃ i : s, U i := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨ρ,subord⟩ := SmoothPartitionOfUnity.exists_isSubordinate realModel isClosed_univ
    (fun i : s => U i) (fun i => opn i) cov
  let f (i : s) := (ρ i : Resolved → ℝ)
  have hf (i : s) : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (f i) := (ρ i).contMDiff
  have one : cutCov (fun z => ∑ i : s, f i z) a = a := by
    funext z
    have hz : ∑ i : s, f i z = 1 := by
      simpa [finsum_eq_sum_of_fintype,f] using ρ.sum_eq_one (mem_univ z)
    rw [cutCov,hz,one_smul]
  have point (x) : M.testMoment a e x = ∑ i : s, M.testMoment (cutCov (f i) a) e x := by
    rw [←M.cut_test_sum ha e _ f hf x,one]
  have vanish (i : s) : (∫ y, M.testMoment (cutCov (f i) a) e y ∂flatMeasure) = 0 :=
    M.integral_cut_test ha he hz (hf i) (F i) (subord i)
  simp_rw [point]
  rw [integral_finsetSum _ (fun i _ =>
    (M.testMoment_continuous (cutCov_smooth (hf i) ha) he).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp [vanish]


theorem cut_wedge_add (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (e : ℍ) {f g : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ g) (y : Resolved) :
    M.wedgeMoment (cutCov (fun z => f z + g z) a) e y =
      M.wedgeMoment (cutCov f a) e y + M.wedgeMoment (cutCov g a) e y :=
  M.cut_test_add ha (M.markedTest e) hf hg y

theorem cut_wedge_sum (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (e : ℍ) {ι : Type*} (s : Finset ι) (f : ι → Resolved → ℝ)
    (hf : ∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (f i)) (y : Resolved) :
    M.wedgeMoment (cutCov (fun z => ∑ i ∈ s, f i z) a) e y =
      ∑ i ∈ s, M.wedgeMoment (cutCov (f i) a) e y :=
  M.cut_test_sum ha (M.markedTest e) s f hf y

theorem integral_wedgeMoment (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {e : ℍ} (he : e.re = 0) : (∫ y, M.wedgeMoment a e y ∂flatMeasure) = 0 :=
  M.integral_testMoment ha (M.marked_regular he) (M.marked_cancellation e)

/-- The coordinates of the self-dual output paired with the marked triple.
The anti-self-dual projection pairs to zero by the defining orthogonality. -/
def pairedDerivative (M : IndependentMarking) (a : RealCovector) (y : Resolved) : Period :=
  fun i => M.wedgeMoment a (component i) y

theorem paired_zero (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a) :
    (∀ i, Integrable (fun y => M.pairedDerivative a y i) flatMeasure) ∧
    moment (M.pairedDerivative a) = 0 := by
  constructor
  · intro i
    exact (M.wedgeMoment_continuous ha (e:=component i) rfl).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  funext i
  exact M.integral_wedgeMoment ha (e:=component i) rfl

theorem paired_augmented_unique (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8)
    {a : RealCovector} (ha : SmoothCovector a) {f : Resolved → Period} {v : Period}
    (eq : M.pairedDerivative a + M.basisTerm v = f) :
    v = harmonicCoeff p f ∧ M.pairedDerivative a = M.removeMoments p f := by
  have sub : f - M.basisTerm v = M.pairedDerivative a := sub_eq_of_eq_add eq.symm
  have hi (i) : Integrable (fun y => f y i) flatMeasure := by
    rw [←eq]
    exact ((M.paired_zero ha).1 i).add ((M.basis_moment h v).1 i)
  have hv := (M.zero_moment_iff h hp hi v).mp (by rw [sub,(M.paired_zero ha).2])
  exact ⟨hv,by rw [removeMoments,←hv,sub]⟩

end Ricci5.Kummer.Forms.IndependentMarking
