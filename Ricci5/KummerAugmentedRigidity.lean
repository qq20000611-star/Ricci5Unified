import Ricci5.KummerClosedCovectorExact
import Ricci5.KummerBundledMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Energy identity and rigidity of the homogeneous equations for a
positive metric dual, with the canonical volume of the marked triple. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open DifferentialGeometry

theorem potential_pairing {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a)
    (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V) (hd : IsFlatDivergence V 0) :
    Continuous (fun y => a y (V y)) ∧ (∫ y, a y (V y) ∂flatMeasure) = 0 := by
  obtain ⟨f,hf,df⟩ := closed_covector_exact ha hc
  have eq : (fun y => a y (V y)) = weightedDiv P f V 0 := by
    funext y
    let F := P.frame y
    change a y (V y) = fderiv ℝ (inCoordinates F f) F.parameter.val (realFrame F (V y)) + f y * 0
    rw [df F,covChart_eval,ContinuousLinearEquiv.symm_apply_apply,mul_zero,add_zero]
  rw [eq]
  exact ⟨divergence_continuous (cutFlux_smooth hV hf) (cutFlux_product P hV hd hf),
    integral_flat_divergence P (cutFlux_smooth hV hf) (cutFlux_product P hV hd hf)⟩

theorem flux_rigidity {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a)
    (P : BackgroundScale) {V : RealFlux} (hV : SmoothFlux V) (hd : IsFlatDivergence V 0)
    (pos : ∀ y, a y ≠ 0 → 0 < a y (V y)) : a = 0 := by
  obtain ⟨cont,zero⟩ := potential_pairing ha hc P hV hd
  have nn (y) : 0 ≤ a y (V y) := by
    by_cases h : a y = 0
    · simp [h]
    exact (pos y h).le
  have hi : Integrable (fun y => a y (V y)) flatMeasure :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ae := (integral_eq_zero_iff_of_nonneg nn hi).mp zero
  have e := Measure.eq_of_ae_eq ae cont continuous_const
  funext y
  by_contra hn
  exact (pos y hn).ne' (congrFun e y)

def metricFlatEquiv (g : SmoothRiemannianMetric realModel Resolved) (y : Resolved) :
    TangentSpace realModel y ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace realModel y) := by
  let L : TangentSpace realModel y →ₗ[ℝ] Module.Dual ℝ (TangentSpace realModel y) :=
    { toFun := fun v => (g.inner y v).toLinearMap
      map_add' := by intro u v; ext w; simp
      map_smul' := by intro c u; ext w; simp }
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra ne
    have z : g.inner y v v = 0 := DFunLike.congr_fun hv v
    exact (g.pos y v ne).ne' z
  exact LinearMap.linearEquivOfInjective L inj Subspace.dual_finrank_eq.symm

def raisedCovector (g : SmoothRiemannianMetric realModel Resolved) (a : RealCovector) :
    RealFlux := fun y => (metricFlatEquiv g y).symm (a y).toLinearMap

theorem raisedCovector_pair (g : SmoothRiemannianMetric realModel Resolved) (a : RealCovector)
    (y : Resolved) (v : TangentSpace realModel y) : g.inner y (raisedCovector g a y) v = a y v :=
  DFunLike.congr_fun ((metricFlatEquiv g y).apply_symm_apply (a y).toLinearMap) v

def dualFlux (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    (a : RealCovector) := cutFlux (raisedCovector g a) M.volumeFactor

theorem dualFlux_positive (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved) (a : RealCovector)
    (y : Resolved) (ne : a y ≠ 0) : 0 < a y (M.dualFlux g a y) := by
  have hn : raisedCovector g a y ≠ 0 := by
    intro hz
    apply ne
    apply ContinuousLinearMap.ext
    intro v
    rw [←raisedCovector_pair g a y v,hz]
    simp
  have pos := g.pos y _ hn
  rw [raisedCovector_pair] at pos
  obtain ⟨l,b,_⟩ := M.volume_point h y
  rw [dualFlux,cutFlux,map_smul,smul_eq_mul]
  exact mul_pos (l.trans_le b) pos

theorem augmented_rigidity (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) (hs : SmoothFlux (M.dualFlux g a))
    {c : ℝ} {v : Period} (h₁ : M.ScalarEquation (M.dualFlux g a) 0 c)
    (h₂ : M.pairedDerivative a + M.basisTerm v = 0) : a = 0 ∧ c = 0 ∧ v = 0 := by
  obtain ⟨e₁,e₂,div,closed⟩ := (M.augmented_homogeneous_iff h hp hs ha c v).mp ⟨h₁,h₂⟩
  exact ⟨flux_rigidity ha closed M.atlas hs div (M.dualFlux_positive h g a),e₁,e₂⟩

end Ricci5.Kummer.Forms.IndependentMarking
