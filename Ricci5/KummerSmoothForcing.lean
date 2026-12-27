import Ricci5.KummerGramVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The nonlinear right hand side is an actual smooth zero-moment source
for the paired operator on the real manifold. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Matrix RealGeometry
open private pf_smoothAt from Ricci5.KummerGlobalMongeDensity

def testPair (M : IndependentMarking) (U V : WedgeTest) (y : Resolved) : ℝ :=
  let F := M.atlas.frame y
  formPfCross (U F.index F.parameter.val) (V F.index F.parameter.val) /
    (2 * Complex.normSq F.index.areaCoefficient)

theorem testPair_smooth (M : IndependentMarking) {U V : WedgeTest}
    (hu : M.RegularTest U) (hv : M.RegularTest V) :
    ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (M.testPair U V) := by
  intro y
  let F := M.atlas.frame y
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  let f := fun x => formPfCross (U F.index x) (V F.index x) /
      (2 * Complex.normSq F.index.areaCoefficient)
  have sm : ContDiffAt ℝ ∞ f (F.chart y) := by
    rw [F.value]
    have a := hu.smooth F
    have b := hv.smooth F
    exact (((pf_smoothAt (a.add b)).sub (pf_smoothAt a)).sub (pf_smoothAt b)).div_const _
  have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  apply (sm.contMDiffAt.comp y hc).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source,
    (F.index.active_open _).mem_nhds (M.atlas.frame_active y)] with z hz ht
  obtain ⟨p,hp⟩ := F.index.source_rep hz
  let G : SurfaceFrame z := ⟨F.index,p,hp⟩
  let H := M.atlas.frame z
  have e : F.chart z = G.parameter.val := G.value
  rw [Function.comp_apply,e]
  let T := fderiv ℝ (G.chart ∘ H.chart.symm) H.parameter.val
  have cross := cross_transform (T:=T) (hu.natural H G (M.atlas.frame_active z) ht)
    (hv.natural H G (M.atlas.frame_active z) ht)
  apply (div_eq_div_iff (area_nonzero H.index) (area_nonzero G.index)).mpr
  rw [cross,area_jacobian H G]
  unfold T
  ring

theorem testPair_axis (M : IndependentMarking) (A : Mat) (i j : Fin 3) :
    (fun y => M.axisGram A y i j) = M.testPair (M.markedTest (axis (A i)))
      (M.markedTest (axis (A j))) :=
  funext fun y => M.axis_gram_pf A y i j

theorem testPair_quad (M : IndependentMarking) (a : Potentials) (i j : Fin 3) :
    (fun y => M.quadraticRows a y i j) = M.testPair (exactTest (a i)) (exactTest (a j)) := rfl

theorem gramForcing_smooth (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i j : Fin 3) :
    ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => M.gramForcing A a y i j) := by
  have hg : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => M.axisGram A y i j) := by
    rw [M.testPair_axis]
    exact M.testPair_smooth (M.marked_regular (e:=axis (A i)) rfl)
      (M.marked_regular (e:=axis (A j)) rfl)
  have he : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => M.quadraticRows a y i j) := by
    rw [M.testPair_quad]
    exact M.testPair_smooth (M.exact_regular (ha i)) (M.exact_regular (ha j))
  change ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y =>
    (1/2 : ℝ) * ((1:Mat) i j - M.axisGram A y i j - M.quadraticRows a y i j))
  have hc : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun _ : Resolved => (1:Mat) i j) := contMDiff_const
  exact (contMDiff_const (c:=(1/2:ℝ))).mul ((hc.sub hg).sub he)

theorem balanced_smooth (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) :
    ContMDiff realModel 𝓘(ℝ,Period) ∞ (M.balancedData A a i) := by
  apply contMDiff_pi_space.mpr
  intro j
  simp only [balancedData,mulVec,dotProduct,Fin.sum_univ_three]
  have term (k : Fin 3) : ContMDiff realModel 𝓘(ℝ,ℝ) ∞
      (fun y => A⁻¹ j k * M.gramForcing A a y i k) :=
    contMDiff_const.mul (M.gramForcing_smooth A ha i k)
  exact ((term 0).add (term 1)).add (term 2)

theorem balanced_projection (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) (i : Fin 3) :
    ContMDiff realModel 𝓘(ℝ,Period) ∞ (M.balancedData A a i) ∧
    moment (M.balancedData A a i) = 0 ∧
    M.removeMoments p (M.balancedData A a i) = M.balancedData A a i := by
  have z := (M.balanced_moments h hn ha i).2
  refine ⟨M.balanced_smooth A ha i,z,?_⟩
  funext y
  simp [removeMoments,harmonicCoeff,z,basisTerm]

/-- All nine augmentation coefficients disappear in the nonlinear problem.
The normalized intersection identity itself supplies the required inverse. -/
theorem balanced_augmented_iff (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) (v : Fin 3 → Period) :
    (∀ i, M.pairedDerivative (a i) + M.basisTerm (v i) = M.balancedData A a i) ↔
      v = 0 ∧ ∀ y, M.correctedGram A a y = 1 ∧
        (M.linearRows A a y)ᵀ = M.linearRows A a y := by
  have inv : (Aᵀ * A) * intersection p = 1 := by
    rw [mul_assoc]
    exact mul_eq_one_comm.mp hn
  have cancel : M.basisTerm 0 = 0 := by funext y; simp [basisTerm]
  rw [←M.balanced_iff hn]
  constructor
  · intro sol
    have van : v = 0 := by
      funext i
      have z := (M.balanced_moments h hn ha i).2
      rw [←sol i] at z
      obtain ⟨id,ed⟩ := M.paired_zero (ha i)
      obtain ⟨ib,eb⟩ := M.basis_moment h (v i)
      have k : intersection p *ᵥ v i = 0 := by
        rw [←eb]
        funext j
        have q := congrFun z j
        have r := congrFun ed j
        change (∫ y, M.pairedDerivative (a i) y j ∂flatMeasure) = 0 at r
        simp only [moment,Pi.add_apply,Pi.zero_apply,integral_add (id j) (ib j),r,zero_add] at q ⊢
        exact q
      change v i = 0
      calc
        v i = ((Aᵀ * A) * intersection p) *ᵥ v i := by rw [inv,one_mulVec]
        _ = 0 := by rw [←mulVec_mulVec,k,mulVec_zero]
    subst v
    exact ⟨rfl,fun i => by simpa only [Pi.zero_apply,cancel,add_zero] using sol i⟩
  · rintro ⟨rfl,eq⟩ i
    simp only [Pi.zero_apply,cancel,add_zero,eq]

end Ricci5.Kummer.Forms.IndependentMarking
