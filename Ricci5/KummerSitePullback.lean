import Ricci5.KummerRoughSite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The differential of the parametrization pulls back the intrinsic metric
and covectors simultaneously. Equality of Gram matrices follows by real
polarization, without a normalization factor in the complex coordinates. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

namespace RoughSite

private theorem gram_of_energy (P : BackgroundScale) (x : Resolved)
    (B : R →L[ℝ] TangentSpace realModel x) (A : Mat) (hp : A.PosDef)
    (h : ∀ v : R, v ⬝ᵥ (A *ᵥ v) = P.energy x (complexTangent x (B v))) (i j : Fin 4) :
    A i j = (smoothMetric P).inner x (B (ax i)) (B (ax j)) := by
  have sq (v : R) : v ⬝ᵥ (A *ᵥ v) = (smoothMetric P).inner x (B v) (B v) := by
    rw [smoothMetric_pair,pairing,P.metric_diagonal,Complex.ofReal_re,h]
  have e := sq (ax i + ax j)
  rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sq (ax i),sq (ax j),
    map_add B,map_add,map_add,_root_.add_apply,_root_.add_apply,
    (smoothMetric P).symm x (B (ax j)) (B (ax i))] at e
  have cross (a b : Fin 4) : ax a ⬝ᵥ (A *ᵥ ax b) = A a b := by
    rw [ax,ax,single_dotProduct,one_mul,Matrix.mulVec_single_one]; rfl
  have sym : A j i = A i j := by simpa using hp.isHermitian.apply i j
  rw [cross,cross,sym] at e
  linarith

variable (i : ChartIndex) [Nonempty i.domain] (φ : R → C2) (z : R)

theorem local_smooth (hz : ContDiffAt ℝ (⊤ : ℕ∞) φ z) (hd : φ z ∈ i.domain) :
    ContMDiffAt 𝓘(ℝ,R) realModel (⊤ : ℕ∞) (i.chart.symm ∘ φ) z := by
  have s : ContMDiffAt complexCoordinatesModel realModel (⊤ : ℕ∞) i.chart.symm (φ z) :=
    (realChart_symm_smooth (i.atParam ⟨_,hd⟩)).contMDiffAt
      (i.chart.open_target.mem_nhds (by rw [i.chart_target]; exact hd))
  exact s.comp z hz.contMDiffAt

/-- Test an arbitrary real scalar on the tangent bundle. The dependent
base point in the inverse chart is transported by its actual derivative. -/
theorem test_tangent (hz : ContDiffAt ℝ (⊤ : ℕ∞) φ z)
    (p : i.domain) (e : φ z = p.val) (a : R)
    (L : (x : Resolved) → SurfaceTangent x → ℝ) :
    L ((i.chart.symm ∘ φ) z) (complexTangent _
      (mfderiv 𝓘(ℝ,R) realModel (i.chart.symm ∘ φ) z a)) =
    L (i.param p) ((i.atParam p).components.symm (fderiv ℝ φ z a)) := by
  have s : ContMDiffAt complexCoordinatesModel realModel (⊤ : ℕ∞) i.chart.symm (φ z) :=
    (realChart_symm_smooth (i.atParam p)).contMDiffAt
      (i.chart.open_target.mem_nhds (by rw [i.chart_target,e]; exact p.property))
  let v := fderiv ℝ φ z a
  have eq : (⟨(i.chart.symm ∘ φ) z,mfderiv 𝓘(ℝ,R) realModel (i.chart.symm ∘ φ) z a⟩ :
      TangentBundle realModel Resolved) = ⟨i.param p,coordinateField i v (i.param p)⟩ := by
    rw [mfderiv_comp z (s.mdifferentiableAt (by simp))
      (hz.differentiableAt (by simp)).mdifferentiableAt,mfderiv_eq_fderiv,
      coordinateField_eq i v (i.param_mem_source p),i.chart_param]
    change tangentMap complexCoordinatesModel realModel i.chart.symm
      (⟨φ z,v⟩ : TangentBundle complexCoordinatesModel C2) = _
    rw [e]
  have equal := congrArg (fun u : TangentBundle realModel Resolved =>
    L u.1 (complexTangent u.1 u.2)) eq
  refine equal.trans (congrArg (L (i.param p)) ?_)
  rw [coordinateField_value]
  apply (i.atParam p).components.injective
  rw [complexTangent_in_chart,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem pullback {P : BackgroundScale} {g : R → Mat} {u : OneForm → R → R}
    {q : R} (s : RoughSite P g u q) [Nonempty s.index.domain] :
    let F := s.index.chart.symm ∘ s.param
    ∀ᶠ z in 𝓝 q, MDifferentiableAt 𝓘(ℝ,R) realModel F z ∧ (g z).PosDef ∧
      (∀ k l, g z k l = (smoothMetric P).inner (F z)
        (mfderiv 𝓘(ℝ,R) realModel F z (ax k)) (mfderiv 𝓘(ℝ,R) realModel F z (ax l))) ∧
      ∀ (T : Covector P) (k : Fin 4), u (readForm T) z k =
        readReal T (F z) (mfderiv 𝓘(ℝ,R) realModel F z (ax k)) := by
  intro F
  filter_upwards [s.smooth,s.data] with y hy data
  obtain ⟨p,e,hg,hu⟩ := data
  have hd : s.param y ∈ s.index.domain := e.symm ▸ p.property
  have tr := test_tangent s.index s.param y hy p e
  refine ⟨(local_smooth s.index s.param y hy hd).mdifferentiableAt (by simp),
    hg.positive,gram_of_energy P (F y) (mfderiv 𝓘(ℝ,R) realModel F y) _ hg.positive ?_,?_⟩
  · intro v
    have a := hg.energy (coord.symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at a
    exact a.trans (tr v P.energy).symm
  · intro T k
    have a := hu (readForm T) (coord.symm (ax k))
    rw [ContinuousLinearEquiv.apply_symm_apply] at a
    rw [← read_eval]
    have b := a.trans (tr (ax k) (fun x v => (readForm T x v).re)).symm
    simpa only [ax,dotProduct_single,mul_one] using b

end RoughSite
end Ricci5.Kummer.RealGeometry
