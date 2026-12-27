import Ricci5.KummerOrbitVariableChain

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

theorem jet_zoom_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List C2) (x z : C2) (c : ℝ) {B : C2 → E} (hb : ContDiffAt ℝ ∞ B (zoom x c c z)) :
    jetList l (B ∘ zoom x c c) z = c^l.length • jetList l B (zoom x c c z) := by
  let f := zoom x c c

  induction l generalizing B with
  | nil => simp [jetList]
  | cons v l ih =>
    let L := c • ContinuousLinearMap.id ℝ E
    have ge : along v (B ∘ f) =ᶠ[𝓝 z] L ∘ (along v B ∘ f) := by
      have hf : Tendsto f (𝓝 z) (𝓝 (f z)) := (zoom_smooth x c c).continuous.continuousAt
      filter_upwards [hf.eventually ((hb.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually
        (by simp))] with y hy
      have e := (hy.differentiableAt (by simp)).hasFDerivAt.comp y
        ((zoom_smooth x c c).differentiable (by simp) y).hasFDerivAt
      change fderiv ℝ (B ∘ zoom x c c) y v = c • fderiv ℝ B (f y) v
      rw [e.fderiv,zoom_deriv,ContinuousLinearMap.comp_apply,
        show stretchMap c c v = c • v from rfl,map_smul]
    have sm : ContDiffAt ℝ ∞ (along v B) (f z) := jet_smooth [v] hb
    have sm' : ContDiffAt ℝ ∞ (along v B ∘ f) z :=
      ContDiffAt.comp z sm (zoom_smooth x c c).contDiffAt
    rw [jetList,(jet_germ l ge).self_of_nhds,jet_linear l L sm',ih sm]
    change c • (c^l.length • jetList l (along v B) (f z)) = _
    rw [smul_smul,List.length_cons,pow_succ',jetList]


theorem zoom_nested (o x z : C2) (r t c : ℝ) :
    zoom (zoom o r t x) (r*c) (t*c) z = zoom o r t (zoom x c c z) := by
  change o + stretchMap r t x + stretchMap (r*c) (t*c) z = o + stretchMap r t (x + c • z)
  rw [map_add,←add_assoc]
  congr 1
  change ((r*c) • z.1,(t*c) • z.2) = (r • c • z.1,t • c • z.2)
  rw [mul_smul,mul_smul]

theorem lift_nested (r t : ℝ) {c : ℝ} (cp : 0 < c) : liftTwo (r*c) (t*c) = liftTwo r t := by
  have e (x : C2) : stretchMap (r*c) (t*c) x = c • stretchMap r t x := by
    change ((r*c) • x.1,(t*c) • x.2) = (c • r • x.1,c • t • x.2)
    rw [mul_comm r,mul_comm t,mul_smul,mul_smul]
  ext B z
  have hz : z = ![z 0,z 1] := by funext j;fin_cases j <;> rfl
  rw [hz,liftTwo_eval,liftTwo_eval,e,e]
  have eq : ![c • stretchMap r t (z 0),c • stretchMap r t (z 1)] = (fun j => c • (stretchMap r t ∘ z) j) := by
    funext j;fin_cases j <;> rfl
  rw [eq,B.map_smul_univ (fun _ => c) (stretchMap r t ∘ z),Fin.prod_univ_two,smul_eq_mul,←sq]
  have h : stretchMap r t ∘ z = ![stretchMap r t (z 0),stretchMap r t (z 1)] := by
    funext j;fin_cases j <;> rfl
  rw [h,show r*c*(t*c)=r*t*c^2 by ring,mul_inv]
  field_simp

theorem nested_triple (i : ChartIndex) (o x : C2) (r t : ℝ) {c : ℝ} (cp : 0 < c)
    (b : SmoothPotentialTriple) :
    chartTriple i (zoom o r t x) (r*c) (t*c) b = chartTriple i o r t b ∘ zoom x c c := by
  funext z j
  simp only [chartTriple,Function.comp_apply,scaledExact,lift_nested r t cp,zoom_nested]

end Ricci5.Kummer.Forms.IndependentMarking
