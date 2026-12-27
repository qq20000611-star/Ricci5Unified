import Ricci5.KummerAdjointBound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Pass from a bound for the adjoint to one L² representative valid for all
smooth tests at once. The algebraic section below acts only on the image. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open scoped RealInnerProductSpace

theorem hilbert_lift_functional {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) {K : ℝ} (hk : 0 < K)
    (bd : ∀ x, (L x)^2 ≤ K^2 * ‖T x‖^2) :
    ∃ w : H, ‖w‖ ≤ K ∧ ∀ x, ⟪w,T x⟫ = L x := by
  have bound (x) : ‖L x‖ ≤ K * ‖T x‖ := by
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (mul_nonneg hk.le (norm_nonneg _))
    rw [sq_abs,mul_pow]
    exact bd x
  obtain ⟨R,hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have right (z : LinearMap.range T) : T (R z) = z :=
    congrArg Subtype.val (LinearMap.congr_fun hr z)
  have agree (x : E) : L (R (T.rangeRestrict x)) = L x := by
    have h := bound (R (T.rangeRestrict x) - x)
    rw [map_sub,map_sub,right,show (T.rangeRestrict x).val = T x from rfl,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have le (z : LinearMap.range T) : ‖(L.comp R) z‖ ≤ K * ‖z‖ := by
    rw [LinearMap.comp_apply]
    exact (bound (R z)).trans_eq (by rw [right]; rfl)
  let F := (L.comp R).mkContinuous K le
  obtain ⟨G,hG,nG⟩ := exists_extension_norm_eq (LinearMap.range T) F
  refine ⟨(InnerProductSpace.toDual ℝ H).symm G,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map,nG]
    exact F.opNorm_le_bound hk.le le
  · intro x
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hG (T.rangeRestrict x)).trans (agree x)

def rowClass : Submodule ℝ RowFunctions where
  carrier := {f | ∀ i, ScalarSmoothOnK3 (f i)}
  zero_mem' := fun _ => contMDiff_const
  add_mem' := fun {_ _} hf hg i => (hf i).add (hg i)
  smul_mem' := fun c _ hf i => (contMDiff_const (c:=c)).mul (hf i)

theorem row_class_smooth (f : rowClass) : ∀ i, ScalarSmoothOnK3 (f.val i) := f.property

def sourceLinear {u : Resolved → Period} (hu : SmoothRows u) : rowClass →ₗ[ℝ] ℝ where
  toFun f := rowFunctional u f.val
  map_add' f g := by
    have intg (w : rowClass) : Integrable
        (fun y => ∑ i, w.val i y * u y i) flatMeasure := by
      have c : Continuous (fun y => ∑ i, w.val i y * u y i) :=
        continuous_finsetSum _ (fun i _ => ((row_class_smooth w i).continuous.mul (hu i).continuous))
      exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [rowFunctional,Submodule.coe_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact integral_add (intg f) (intg g)
  map_smul' c f := by
    simp only [rowFunctional,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      mul_assoc,←Finset.mul_sum,integral_const_mul,RingHom.id_apply]

def probeLinear (M : IndependentMarking) (j : Probe) : rowClass →ₗ[ℝ] C(Resolved,ℝ) where
  toFun f := ⟨M.rowTest f.val j.val,(M.rowTest_smooth (row_class_smooth f) j.property).continuous⟩
  map_add' f g := by
    ext y
    let F := M.atlas.frame y
    have e (i) : chartTest M.atlas ((f+g : rowClass).val i) y =
        chartTest M.atlas (f.val i) y + chartTest M.atlas (g.val i) y := by
      change fderiv ℝ (inCoordinates F (f.val i) + inCoordinates F (g.val i)) F.parameter.val = _
      exact fderiv_add ((smooth_inCoordinates (row_class_smooth f i) F).differentiableAt (by simp))
        ((smooth_inCoordinates (row_class_smooth g i) F).differentiableAt (by simp))
    change M.rowTest (f+g : rowClass).val j.val y =
      M.rowTest f.val j.val y + M.rowTest g.val j.val y
    unfold rowTest
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [M.jacobian_formula (row_class_smooth (f+g) i) j.property,
      M.jacobian_formula (row_class_smooth f i) j.property,
      M.jacobian_formula (row_class_smooth g i) j.property,e,map_add,LinearMap.add_apply,add_div]
  map_smul' c f := by
    ext y
    let F := M.atlas.frame y
    have e (i) : chartTest M.atlas ((c • f : rowClass).val i) y =
        c • chartTest M.atlas (f.val i) y := by
      change fderiv ℝ (c • inCoordinates F (f.val i)) F.parameter.val = _
      exact fderiv_const_smul ((smooth_inCoordinates (row_class_smooth f i) F).differentiableAt (by simp)) c
    change M.rowTest (c • f : rowClass).val j.val y = c * M.rowTest f.val j.val y
    unfold rowTest
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [M.jacobian_formula (row_class_smooth (c • f) i) j.property,
      M.jacobian_formula (row_class_smooth f i) j.property,e,map_smul,LinearMap.smul_apply,
      smul_eq_mul,mul_div_assoc]

abbrev ProbeSpace (S : Finset Probe) := PiLp 2 (fun _ : ↥S => Lp ℝ 2 flatMeasure)

def adjointLinear (M : IndependentMarking) (S : Finset Probe) : rowClass →ₗ[ℝ] ProbeSpace S where
  toFun f := WithLp.toLp 2 fun j : ↥S => ContinuousMap.toLp 2 flatMeasure ℝ (M.probeLinear j.val f)
  map_add' f g := by
    ext j : 1
    change ContinuousMap.toLp 2 flatMeasure ℝ (M.probeLinear j.val (f+g)) =
      ContinuousMap.toLp 2 flatMeasure ℝ (M.probeLinear j.val f) +
        ContinuousMap.toLp 2 flatMeasure ℝ (M.probeLinear j.val g)
    rw [map_add,map_add]
  map_smul' c f := by
    ext j : 1
    change ContinuousMap.toLp 2 flatMeasure ℝ (M.probeLinear j.val (c • f)) =
      c • ContinuousMap.toLp 2 flatMeasure ℝ (M.probeLinear j.val f)
    rw [map_smul,map_smul]

theorem adjointLinear_sq (M : IndependentMarking) (S : Finset Probe) (f : rowClass) :
    ‖M.adjointLinear S f‖^2 =
      ∑ j ∈ S, ∫ y, (M.rowTest f.val j.val y)^2 ∂flatMeasure := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,←Finset.sum_attach S,Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro j _
  let F := M.probeLinear j.val f
  change ⟪ContinuousMap.toLp 2 flatMeasure ℝ F,ContinuousMap.toLp 2 flatMeasure ℝ F⟫ =
    ∫ y, (F y)^2 ∂flatMeasure
  rw [ContinuousMap.inner_toLp]
  simp [sq]

end Ricci5.Kummer.Forms.IndependentMarking
