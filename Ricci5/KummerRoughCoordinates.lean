import Ricci5.KummerSitePullback
import Ricci5.KummerParamFields
import Ricci5.KummerFrameKoszul
import Ricci5.KummerCovDiff
import Ricci5.KummerRoughTraceLinear

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Comparing the two covariant derivatives in a reparametrized chart.
The first derivative formula holds on a neighbourhood. Its derivative
therefore determines the leading term of the second formula. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

abbrev SiteFields := Fin 4 → (y : Resolved) → TangentSpace realModel y

/-- Pointwise frame identities. Nothing is required outside the chart. -/
structure SiteFrame (P : BackgroundScale) (g : R → Mat) (u : OneForm → R → R)
    (F : R → Resolved) (X : SiteFields) (z : R) : Prop where
  diff : MDifferentiableAt 𝓘(ℝ,R) realModel F z
  smooth : ∀ i, ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
    (fun y => (⟨y,X i y⟩ : TangentBundle realModel Resolved)) (F z)
  commute : ∀ i j, VectorField.mlieBracket realModel (X i) (X j) (F z) = 0
  field : ∀ i, X i (F z) = mfderiv 𝓘(ℝ,R) realModel F z (ax i)
  pos : (g z).PosDef
  metric : ∀ i j, g z i j = (smoothMetric P).inner (F z) (X i (F z)) (X j (F z))
  form : ∀ (T : Covector P) i, u (readForm T) z i = readReal T (F z) (X i (F z))

variable {P : BackgroundScale} {g : R → Mat} {u : OneForm → R → R} {q : R}
  {F : R → Resolved} {X : SiteFields}

theorem RoughSite.frames (s : RoughSite P g u q) :
    ∃ (F : R → Resolved) (X : SiteFields), ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z := by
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

namespace SiteFrame

theorem partial_eq (h : SiteFrame P g u F X q)
    {a : R → ℝ} {b : Resolved → ℝ} (e : a =ᶠ[𝓝 q] b ∘ F)
    (hb : ContMDiffAt realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) b (F q)) (i : Fin 4) :
    partialDeriv a i q = mfderiv realModel 𝓘(ℝ,ℝ) b (F q) (X i (F q)) := by
  have d := mfderiv_comp q (hb.mdifferentiableAt (by simp)) h.diff
  rw [mfderiv_eq_fderiv] at d
  rw [partial_germ_eq e,h.field]
  exact DFunLike.congr_fun d (ax i)

theorem connection (h : ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z) (i j : Fin 4) :
    (leviCivitaConnectionOfMetric (I:=realModel) (smoothMetric P)).toFun (X j) (F q) (X i (F q)) =
      ∑ l, christoffel g q l i j • X l (F q) := by
  have a := h.self_of_nhds
  refine frame_koszul (X:=X) (g:=g) (q:=q) (P:=P)
    (fun k => (a.smooth k).mdifferentiableAt (by simp)) a.commute a.pos a.metric ?_ i j
  intro k r t
  apply a.partial_eq (h.mono fun _ hz => hz.metric r t)
  have b := pairing_smoothAt P (F q) (X r) (X t) (a.smooth r) (a.smooth t)
  simpa only [smoothMetric_pair] using b

theorem first (h : ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z)
    (T : Covector P) (i j : Fin 4) :
    gradOne g (u (readForm T)) q i j =
      readFirst P T (F q) (X i (F q)) (X j (F q)) := by
  have a := h.self_of_nhds
  have de := a.partial_eq (a:=fun z => u (readForm T) z j)
    (b:=fun y => readReal T y (X j y)) (h.mono fun _ hz => hz.form T j)
    (field_eval_smooth T (F q) (X j) (a.smooth j)) i
  rw [readFirst_eq P T _ _ _ (a.smooth j),connection h,gradOne,de,connOne,map_sum]
  simp only [map_smul,smul_eq_mul,a.form]

theorem second (h : ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z)
    (T : Covector P) (i k j : Fin 4) :
    nablaTensor g (gradOne g (u (readForm T))) q i k j =
      readSecond P T (F q) (X i (F q)) (X k (F q)) (X j (F q)) := by
  have a := h.self_of_nhds
  have de := a.partial_eq (a:=fun z => gradOne g (u (readForm T)) z k j)
    (b:=fun y => readFirst P T y (X k y) (X j y))
    ((eventually_eventually_nhds.mpr h).mono fun _ hz => first hz T k j)
    (readFirst_smooth P T (F q) (X k) (X j) (a.smooth k) (a.smooth j)) i
  rw [readSecond_eq P T _ _ _ _ (a.smooth k) (a.smooth j),
    connection h,connection h,nablaTensor,de,
    readFirst_sum_left P T _ (fun l => christoffel g q l i k) (fun l => X l (F q)),
    readFirst_sum_right P T _ (fun l => christoffel g q l i j) (fun l => X l (F q))]
  simp only [first h T]

end SiteFrame
end Ricci5.Kummer.RealGeometry
