import Ricci5.KummerScalarTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

def chartTest (P : BackgroundScale) (f : Resolved → ℝ) (y : Resolved) : ChartDual :=
  let F := P.frame y
  fderiv ℝ (inCoordinates F f) F.parameter.val

def jacobianRow (M : IndependentMarking) (f g : Resolved → ℝ) (k : Fin 3) (y : Resolved) :=
  M.pairedDerivative (cutCov f (scalarDifferential M.atlas g)) y k

theorem jacobian_formula (M : IndependentMarking) {f g : Resolved → ℝ}
    (hf : ScalarSmoothOnK3 f) (hg : ScalarSmoothOnK3 g) (k : Fin 3) (y : Resolved) :
    let F := M.atlas.frame y
    M.jacobianRow f g k y =
      wedgeBracket (M.blockForm F.index F.parameter.val k)
        (chartTest M.atlas f y) (chartTest M.atlas g y) / (2 * Complex.normSq F.index.areaCoefficient) := by
  intro F
  let a := scalarDifferential M.atlas g
  have ha : SmoothCovector a := scalarDifferential_smooth M.atlas hg
  change M.pairRows F.index F.parameter.val
    (dOne (covChart (cutCov f a) F.index) F.parameter.val) k = _
  rw [dOne_cut a ha hf F,scalarDifferential_closed M.atlas hg F,smul_zero,zero_add,
    scalarDifferential_eval M.atlas hg F]
  rfl

theorem jacobian_stokes (M : IndependentMarking) {f g : Resolved → ℝ}
    (hf : ScalarSmoothOnK3 f) (hg : ScalarSmoothOnK3 g) (k : Fin 3) :
    Continuous (M.jacobianRow f g k) ∧ (∫ y, M.jacobianRow f g k y ∂flatMeasure) = 0 := by
  have h : SmoothCovector (cutCov f (scalarDifferential M.atlas g)) :=
    cutCov_smooth hf (scalarDifferential_smooth _ hg)
  exact ⟨M.wedgeMoment_continuous h (e:=component k) rfl,M.integral_wedgeMoment h rfl⟩

abbrev RowFunctions := Fin 3 → Resolved → ℝ

def rowGrad (P : BackgroundScale) (f : RowFunctions) (y : Resolved) (k : Fin 3) :=
  chartTest P (f k) y

def cyclicIntegralDensity (M : IndependentMarking) (f : RowFunctions) (y : Resolved) :=
  M.cyclicDensity y (rowGrad M.atlas f y)

theorem cyclic_stokes (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) :
    Continuous (M.cyclicIntegralDensity f) ∧ (∫ y, M.cyclicIntegralDensity f y ∂flatMeasure) = 0 := by
  have eq : M.cyclicIntegralDensity f = fun y =>
      M.jacobianRow (f 1) (f 2) 0 y + M.jacobianRow (f 2) (f 0) 1 y +
      M.jacobianRow (f 0) (f 1) 2 y := by
    funext y
    rw [M.jacobian_formula (hf _) (hf _),M.jacobian_formula (hf _) (hf _),
      M.jacobian_formula (hf _) (hf _),←add_div,←add_div]
    rfl
  obtain ⟨c₀,e₀⟩ := M.jacobian_stokes (hf 1) (hf 2) 0
  obtain ⟨c₁,e₁⟩ := M.jacobian_stokes (hf 2) (hf 0) 1
  obtain ⟨c₂,e₂⟩ := M.jacobian_stokes (hf 0) (hf 1) 2
  have integr {g : Resolved → ℝ} (h : Continuous g) : Integrable g flatMeasure :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [eq]
  refine ⟨(c₀.add c₁).add c₂,?_⟩
  have c : Continuous (fun y => M.jacobianRow (f 1) (f 2) 0 y + M.jacobianRow (f 2) (f 0) 1 y) := c₀.add c₁
  rw [integral_add (integr c) (integr c₂),integral_add (integr c₀) (integr c₁),
    e₀,e₁,e₂,add_zero,add_zero]

theorem adjoint_constant (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : RowFunctions} (hf : ∀ i, ScalarSmoothOnK3 (f i))
    (he : ∀ y, M.adjointEquation y (rowGrad M.atlas f y)) :
    ∃ c : Period, ∀ i y, f i y = c i := by
  obtain ⟨t,sg⟩ := M.adjoint_coercive gap
  obtain ⟨cont,zero⟩ := M.cyclic_stokes hf
  have ct : Continuous (fun y => t * M.cyclicIntegralDensity f y) := continuous_const.mul cont
  have nn (y) : 0 ≤ t * M.cyclicIntegralDensity f y := (sg _ _ (he y)).1
  have hz : (∫ y, t * M.cyclicIntegralDensity f y ∂flatMeasure) = 0 := by
    rw [integral_const_mul,zero,mul_zero]
  have ae := (integral_eq_zero_iff_of_nonneg nn (ct.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).mp hz
  have e := Measure.eq_of_ae_eq ae ct continuous_const
  obtain ⟨o⟩ := (inferInstance : Nonempty Resolved)
  exact ⟨fun i => f i o,fun i y => scalar_constant M.atlas (hf i)
    (fun z => (sg _ _ (he z)).2 (congrFun e z) i) y o⟩
end Ricci5.Kummer.Forms.IndependentMarking
