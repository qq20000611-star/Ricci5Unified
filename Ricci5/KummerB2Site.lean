import Ricci5.KummerSitePullback
import Ricci5.KummerParamFields
import Ricci5.KummerB2Pairing
import Ricci5.KummerB2Trace
import Ricci5.KummerB2Section

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Comparing the two covariant derivatives in a reparametrized chart.
The first derivative formula holds on a neighbourhood. Its derivative
therefore determines the leading term of the second formula. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

abbrev SiteFields := Fin 4 → (y : Resolved) → TangentSpace realModel y

/-- Pointwise frame identities. Nothing is required outside the chart. -/
structure SiteFrame (P : Metric) (g : R → Mat) (u : Section P → R → R)
    (F : R → Resolved) (X : SiteFields) (z : R) : Prop where
  diff : MDifferentiableAt 𝓘(ℝ,R) realModel F z
  smooth : ∀ i, ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
    (fun y => (⟨y,X i y⟩ : TangentBundle realModel Resolved)) (F z)
  commute : ∀ i j, VectorField.mlieBracket realModel (X i) (X j) (F z) = 0
  field : ∀ i, X i (F z) = mfderiv 𝓘(ℝ,R) realModel F z (ax i)
  pos : (g z).PosDef
  metric : ∀ i j, g z i j = P.inner (F z) (X i (F z)) (X j (F z))
  form : ∀ (T : Section P) i, u T z i = readReal T (F z) (X i (F z))

variable {P : Metric} {g : R → Mat} {u : Section P → R → R} {q : R}
  {F : R → Resolved} {X : SiteFields}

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
    (leviCivitaConnectionOfMetric (I:=realModel) P).toFun (X j) (F q) (X i (F q)) =
      ∑ l, christoffel g q l i j • X l (F q) := by
  have a := h.self_of_nhds
  refine frame_koszul (X:=X) (g:=g) (q:=q) (P:=P)
    (fun k => (a.smooth k).mdifferentiableAt (by simp)) a.commute a.pos a.metric ?_ i j
  intro k r t
  apply a.partial_eq (h.mono fun _ hz => hz.metric r t)
  have e : ContMDiffAt realModel (realModel.prod 𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
      (fun x : Resolved => (⟨x, P.inner x (X r x) (X t x)⟩ :
        TotalSpace ℝ (Bundle.Trivial Resolved ℝ))) (F q) :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := R4) (F₂ := R4) (F₃ := ℝ)
      (b := id) (P.contMDiff (F q)) (a.smooth r) (a.smooth t)
  rw [Bundle.contMDiffAt_totalSpace] at e
  exact e.2

theorem first (h : ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z)
    (T : Section P) (i j : Fin 4) :
    gradOne g (u T) q i j =
      readFirst P T (F q) (X i (F q)) (X j (F q)) := by
  have a := h.self_of_nhds
  have de := a.partial_eq (a:=fun z => u T z j)
    (b:=fun y => readReal T y (X j y)) (h.mono fun _ hz => hz.form T j)
    (field_eval_smooth T (F q) (X j) (a.smooth j)) i
  rw [readFirst_eq P T _ _ _ (a.smooth j),connection h,gradOne,de,connOne,map_sum]
  simp only [map_smul,smul_eq_mul,a.form]

theorem second (h : ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z)
    (T : Section P) (i k j : Fin 4) :
    nablaTensor g (gradOne g (u T)) q i k j =
      readSecond P T (F q) (X i (F q)) (X k (F q)) (X j (F q)) := by
  have a := h.self_of_nhds
  have de := a.partial_eq (a:=fun z => gradOne g (u T) z k j)
    (b:=fun y => readFirst P T y (X k y) (X j y))
    ((eventually_eventually_nhds.mpr h).mono fun _ hz => first hz T k j)
    (readFirst_smooth P T (F q) (X k) (X j) (a.smooth k) (a.smooth j)) i
  rw [readSecond_eq P T _ _ _ _ (a.smooth k) (a.smooth j),
    connection h,connection h,nablaTensor,de,
    readFirst_sum_left P T _ (fun l => christoffel g q l i k) (fun l => X l (F q)),
    readFirst_sum_right P T _ (fun l => christoffel g q l i j) (fun l => X l (F q))]
  simp only [first h T]


/-- Local coordinate equation for a genuine tensor section, for any
smooth metric, in a possibly nonlinear chart. -/
theorem equation (h : ∀ᶠ z in 𝓝 q, SiteFrame P g u F X z) (T : Section P) :
    roughOne g (u T) q = u (lap P T) q := by
  have a := h.self_of_nhds
  funext j
  rw [a.form,read_rough_trace P T (F q) (fun i => X i (F q)) (g q)
    a.pos (fun i k => (a.metric i k).symm)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    congrArg ((g q)⁻¹ i k * ·) (SiteFrame.second h T i k j)

end SiteFrame
end Ricci5.Kummer.AxialGauge.Intrinsic
