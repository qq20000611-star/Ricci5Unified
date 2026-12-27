import Ricci5.KummerAugmentedRange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The symbol is written on tangent vectors via the metric flat isomorphism.
Its two-form component is decomposable, hence null for the wedge pairing. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates
open DifferentialGeometry

def simpleTwo (ξ a : C2 →L[ℝ] ℝ) : Two := dOne (ξ.smulRight a) 0

theorem simpleTwo_eval (ξ a : C2 →L[ℝ] ℝ) (u v : C2) :
    simpleTwo ξ a ![u,v] = ξ u * a v - ξ v * a u := by
  rw [simpleTwo,dOne_apply (ξ.smulRight a).differentiableAt,(ξ.smulRight a).fderiv]
  rfl

theorem simpleTwo_null (ξ a : C2 →L[ℝ] ℝ) : formPf (simpleTwo ξ a) = 0 := by
  simp only [formPf,pf,simpleTwo_eval]
  ring

def pairRows (M : IndependentMarking) (i : ChartIndex) (x : C2) : Two →ₗ[ℝ] Period where
  toFun B k := formPfCross B (M.markedTest (component k) i x) / (2 * Complex.normSq i.areaCoefficient)
  map_add' B D := by
    funext k
    simp only [Pi.add_apply,←add_div]
    congr 1
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
    ring
  map_smul' c B := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc]
    congr 1
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring

theorem simple_pairRows_kernel (M : IndependentMarking) (i : ChartIndex) (x : C2)
    (ξ a : C2 →L[ℝ] ℝ) (hz : M.pairRows i x (simpleTwo ξ a) = 0) : simpleTwo ξ a = 0 := by
  let U := fun k => M.markedTest (component k) i x
  have orth (k) : formPfCross (simpleTwo ξ a) (U k) = 0 :=
    (div_eq_zero_iff.mp (congrFun hz k)).resolve_right (area_nonzero i)
  have full (v : Period) : formPfCross (simpleTwo ξ a) (M.markedPlane i x v) = 0 := by
    rw [show M.markedPlane i x = tripleMap U from rfl,cross_linear]
    simp [orth]
  by_contra hn
  exact (negative_complement _ (M.markedPlane_positive i x) full hn).ne (simpleTwo_null ξ a)

def simpleLinear (ξ : C2 →L[ℝ] ℝ) : (C2 →L[ℝ] ℝ) →ₗ[ℝ] Two where
  toFun a := simpleTwo ξ a
  map_add' a b := by
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,ContinuousAlternatingMap.add_apply]
    simp only [simpleTwo_eval,ContinuousLinearMap.add_apply]
    ring
  map_smul' c a := by
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,ContinuousAlternatingMap.smul_apply]
    simp only [simpleTwo_eval,ContinuousLinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def chartLower (g : SmoothRiemannianMetric realModel Resolved) {y : Resolved} (F : SurfaceFrame y) :
    TangentSpace realModel y →ₗ[ℝ] (C2 →L[ℝ] ℝ) where
  toFun v := (g.inner y v).comp (realFrame F).symm.toContinuousLinearMap
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

def markedSymbol (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    {y : Resolved} (ξ : TangentSpace realModel y →L[ℝ] ℝ) :
    TangentSpace realModel y →ₗ[ℝ] ℝ × Period :=
  let F := M.atlas.frame y
  let η := ξ.comp (realFrame F).symm.toContinuousLinearMap
  (-ξ.toLinearMap).prod ((M.pairRows F.index F.parameter.val).comp
    ((simpleLinear η).comp (chartLower g F)))

theorem markedSymbol_bijective (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    {y : Resolved} {ξ : TangentSpace realModel y →L[ℝ] ℝ} (hn : ξ ≠ 0) :
    Bijective (M.markedSymbol g ξ) := by
  let F := M.atlas.frame y
  let η := ξ.comp (realFrame F).symm.toContinuousLinearMap
  have inj : Injective (M.markedSymbol g ξ) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have e : -ξ v = 0 := congrArg Prod.fst hv
    have z := M.simple_pairRows_kernel F.index F.parameter.val η (chartLower g F v)
      (congrArg Prod.snd hv)
    by_contra ne
    apply hn
    apply ContinuousLinearMap.ext
    intro w
    have eq := DFunLike.congr_fun z ![realFrame F w,realFrame F v]
    rw [simpleTwo_eval] at eq
    simp only [η,chartLower,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
      neg_eq_zero.mp e,zero_mul,sub_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (g.pos y v ne).ne'
  have dim : Module.finrank ℝ (TangentSpace realModel y) = Module.finrank ℝ (ℝ × Period) := by
    rw [(realFrame F).toLinearEquiv.finrank_eq,components.finrank_eq]
    simp [Module.finrank_prod,Period]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

end Ricci5.Kummer.Forms.IndependentMarking
