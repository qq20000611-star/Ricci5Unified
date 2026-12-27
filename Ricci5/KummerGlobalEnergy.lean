import Ricci5.KummerCotangentEnergy
import Ricci5.KummerFiveManifold

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real Hilbert completions of smooth complex covectors for either scalar
divergence equation. The norm is the integral of the physical squared dual
length against the selected positive density on the resolution. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration CapVolume

structure Density where
  value : Resolved → ℝ
  cont : Continuous value
  pos : ∀ y, 0<value y

def canonicalDensity : Density := ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one⟩

theorem metric_density_continuous (P : BackgroundScale) : Continuous P.relativeDensity := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨i,p,rfl,hy⟩ := active_charts_cover P.fit y
  apply i.param_embedding.continuousAt_iff.mp
  cases i with
  | window t =>
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [(((ChartIndex.window t).active_open P.S).preimage
      (ChartIndex.window t).param_embedding.continuous).mem_nhds hy] with z hz
    exact P.relativeDensity_exterior hz
  | cap b side =>
    change ContinuousAt (fun z : affineDomain => P.relativeDensity (chartParam b side z)) p
    simp only [P.relativeDensity_cap]
    exact ((capD_smooth P.a P.hS).continuous.comp continuous_subtype_val).continuousAt

def kahlerDensity (P : BackgroundScale) : Density :=
  ⟨P.relativeDensity,metric_density_continuous P,P.relativeDensity_positive⟩

def integralPair (P : BackgroundScale) (θ : Density) (u v : smoothFields) : ℝ :=
  ∫ y, θ.value y * pointPair P u v y ∂flatMeasure

private theorem pair_integrable (P : BackgroundScale) (θ : Density) (u v : smoothFields) :
    Integrable (fun y => θ.value y * pointPair P u v y) flatMeasure :=
  (θ.cont.mul (pairing_continuous P u v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[instance_reducible] def innerCore (P : BackgroundScale) (θ : Density) : InnerProductSpace.Core ℝ smoothFields where
  inner := integralPair P θ
  conj_inner_symm u v := by
    change integralPair P θ v u=integralPair P θ u v
    simp only [integralPair,point_symm P v u]
  re_inner_nonneg u := by
    apply integral_nonneg; intro y
    change 0≤θ.value y*pointPair P u u y
    rw [point_self]
    exact mul_nonneg (θ.pos y).le (dual_nonneg _ _ _)
  add_left u v w := by
    simp only [integralPair,point_add,mul_add]
    exact integral_add (pair_integrable P θ u w) (pair_integrable P θ v w)
  smul_left u v c := by
    change integralPair P θ (c • u) v=c*integralPair P θ u v
    simp only [integralPair,point_smul,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  definite u z := by
    have le (y : Resolved) : 0≤θ.value y*pointPair P u u y := (point_self P u y).symm ▸
      mul_nonneg (θ.pos y).le (dual_nonneg _ _ _)
    have ae := (integral_eq_zero_iff_of_nonneg le (pair_integrable P θ u u)).mp z
    have eqn := Measure.eq_of_ae_eq ae (θ.cont.mul (pairing_continuous P u u)) continuous_const
    apply Subtype.ext; funext y
    apply dual_zero P u y
    have e := congrFun eqn y
    change θ.value y * pointPair P u u y=0 at e
    exact (point_self P u y).symm.trans ((mul_eq_zero.mp e).resolve_left (θ.pos y).ne')

/-- Distinct scale and density choices carry their respective energy norms. -/
def Fields (_P : BackgroundScale) (_θ : Density) : Type := ↥smoothFields

instance (P : BackgroundScale) (θ : Density) : AddCommGroup (Fields P θ) :=
  inferInstanceAs (AddCommGroup smoothFields)
instance (P : BackgroundScale) (θ : Density) : Module ℝ (Fields P θ) :=
  inferInstanceAs (Module ℝ smoothFields)

instance (P : BackgroundScale) (θ : Density) : NormedAddCommGroup (Fields P θ) :=
  (innerCore P θ).toNormedAddCommGroup

instance (P : BackgroundScale) (θ : Density) : NormedSpace ℝ (Fields P θ) := by
  letI : PreInnerProductSpace.Core ℝ smoothFields := (innerCore P θ).toCore
  exact InnerProductSpace.Core.toNormedSpace (𝕜:=ℝ) (F:=↥smoothFields)

instance (P : BackgroundScale) (θ : Density) : InnerProductSpace ℝ (Fields P θ) :=
  @InnerProductSpace.ofCore ℝ ↥smoothFields _ _ _ (innerCore P θ).toCore

abbrev CotangentL2 (P : BackgroundScale) (θ : Density) := UniformSpace.Completion (Fields P θ)

set_option maxHeartbeats 1000000 in
theorem completion_pair (P : BackgroundScale) (θ : Density) (u v : Fields P θ) :
    ⟪(u : CotangentL2 P θ),(v : CotangentL2 P θ)⟫_ℝ=integralPair P θ u v :=
  UniformSpace.Completion.inner_coe (𝕜:=ℝ) u v

end Ricci5.Kummer.Variational
