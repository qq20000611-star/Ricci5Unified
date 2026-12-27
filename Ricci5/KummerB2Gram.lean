import Ricci5.KummerRoughSite
import Ricci5.KummerB2Site

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The differential of the parametrization pulls back the intrinsic metric
and covectors simultaneously. Equality of Gram matrices follows by real
polarization, without a normalization factor in the complex coordinates. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice


def energy (P : Metric) : Energy := fun x v =>
  P.inner x ((complexTangent x).symm v) ((complexTangent x).symm v)

/-- Input in the original holomorphic atlas, independent of the
intrinsic Levi-Civita connection. -/
structure RoughSite (P : Metric) (g : R → Mat) (u : OneForm → R → R)
    (q : R) where
  index : ChartIndex
  param : R → C2
  smooth : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (⊤ : ℕ∞) param z
  bij : Bijective (fderiv ℝ param q)
  data : ∀ᶠ z in 𝓝 q, ∃ p : index.domain, param z = p.val ∧
    Represents (energy P) (fun v => (index.atParam p).components.symm
      (fderiv ℝ param z (coord v))) (g z) ∧
    ∀ (w : OneForm) (v : C2), u w z ⬝ᵥ coord v =
      (w (index.param p) ((index.atParam p).components.symm
        (fderiv ℝ param z (coord v)))).re

namespace RoughSite

private theorem gram_of_energy (P : Metric) (x : Resolved)
    (B : R →L[ℝ] TangentSpace realModel x) (A : Mat) (hp : A.PosDef)
    (h : ∀ v : R, v ⬝ᵥ (A *ᵥ v) = (energy P) x (complexTangent x (B v))) (i j : Fin 4) :
    A i j = P.inner x (B (ax i)) (B (ax j)) := by
  have sq (v : R) : v ⬝ᵥ (A *ᵥ v) = P.inner x (B v) (B v) := by
    rw [h,energy,ContinuousLinearEquiv.symm_apply_apply]
  have e := sq (ax i + ax j)
  rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sq (ax i),sq (ax j),
    map_add B,map_add,map_add,_root_.add_apply,_root_.add_apply,
    P.symm x (B (ax j)) (B (ax i))] at e
  have cross (a b : Fin 4) : ax a ⬝ᵥ (A *ᵥ ax b) = A a b := by
    rw [ax,ax,single_dotProduct,one_mul,Matrix.mulVec_single_one]; rfl
  have sym : A j i = A i j := by simpa using hp.isHermitian.apply i j
  rw [cross,cross,sym] at e
  linarith

theorem pullback {P : Metric} {g : R → Mat} {u : OneForm → R → R}
    {q : R} (s : RoughSite P g u q) [Nonempty s.index.domain] :
    let F := s.index.chart.symm ∘ s.param
    ∀ᶠ z in 𝓝 q, MDifferentiableAt 𝓘(ℝ,R) realModel F z ∧ (g z).PosDef ∧
      (∀ k l, g z k l = P.inner (F z)
        (mfderiv 𝓘(ℝ,R) realModel F z (ax k)) (mfderiv 𝓘(ℝ,R) realModel F z (ax l))) ∧
      ∀ (T : Section P) (k : Fin 4), u (readForm T) z k =
        readReal T (F z) (mfderiv 𝓘(ℝ,R) realModel F z (ax k)) := by
  intro F
  filter_upwards [s.smooth,s.data] with y hy data
  obtain ⟨p,e,hg,hu⟩ := data
  have hd : s.param y ∈ s.index.domain := e.symm ▸ p.property
  have tr := RealGeometry.RoughSite.test_tangent s.index s.param y hy p e
  refine ⟨(RealGeometry.RoughSite.local_smooth s.index s.param y hy hd).mdifferentiableAt (by simp),
    hg.positive,gram_of_energy P (F y) (mfderiv 𝓘(ℝ,R) realModel F y) _ hg.positive ?_,?_⟩
  · intro v
    have a := hg.energy (coord.symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at a
    exact a.trans (tr v (energy P)).symm
  · intro T k
    have a := hu (readForm T) (coord.symm (ax k))
    rw [ContinuousLinearEquiv.apply_symm_apply] at a
    rw [← read_eval]
    have b := a.trans (tr (ax k) (fun x v => (readForm T x v).re)).symm
    simpa only [ax,dotProduct_single,mul_one] using b


variable {P : Metric} {g : R → Mat} {u : OneForm → R → R} {q : R}

theorem frames (s : RoughSite P g u q) :
    ∃ (F : R → Resolved) (X : SiteFields), ∀ᶠ z in 𝓝 q, SiteFrame P g (fun T => u (readForm T)) F X z := by
  obtain ⟨p,hp,_⟩ := s.data.self_of_nhds
  let _ : Nonempty s.index.domain := ⟨p⟩
  have hq : s.param q ∈ s.index.domain := hp.symm ▸ p.property
  obtain ⟨Y,hY⟩ := param_fields s.index s.param q s.smooth s.bij hq
  refine ⟨s.index.chart.symm ∘ s.param,Y,?_⟩
  filter_upwards [hY,s.pullback] with z hz h
  refine ⟨h.1,hz.1,hz.2.1,hz.2.2,h.2.1,?_,?_⟩
  · intro i j
    rw [hz.2.2,hz.2.2]
    exact h.2.2.1 i j
  · intro T i
    rw [hz.2.2]
    exact h.2.2.2 T i

theorem equation (s : RoughSite P g u q) (T : Section P) :
    roughOne g (u (readForm T)) q = u (readForm (lap P T)) q := by
  obtain ⟨F,Y,h⟩ := s.frames
  exact SiteFrame.equation h T

end RoughSite
end Ricci5.Kummer.AxialGauge.Intrinsic
