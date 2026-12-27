import Ricci5.KummerFirstOrderDivergence

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A local first-order estimate for the divergence-form operator on each
fixed chart. The constants can depend on the fibre and on the centre. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

def ChartEstimate (A : C2 → SystemMatrix) (U : Set C2) (K : ℝ) : Prop :=
  ∀ u : ChartVector, LocalJetTest u U →
    (∫ x, realEnergy (firstJetAt u x) ∂windowHaar) ≤ K *
      ((∫ x, realEnergy (divergenceRows A u x) ∂windowHaar) +
        ∫ x, realEnergy (valueAt u x) ∂windowHaar)

theorem chart_estimate_of_principal (A : C2 → SystemMatrix) (U : Set C2)
    (ha : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) {c L : ℝ} (hc : 0 < c) (hl : 0 < L)
    (principal : ∀ u : ChartVector, LocalJetTest u U →
      (∫ x, realEnergy (firstJetAt u x) ∂windowHaar) ≤
        c * ∫ x, realEnergy (principalRows A u x) ∂windowHaar)
    (lower : ∀ x ∈ U, ∀ v, realEnergy (lowerJet (jetCoefficientDerivative A x) v) ≤
      L * realEnergy v) : ChartEstimate A U (c * (2+2*L)) := by
  intro u hu
  have ip := hu.principal_integrable (A:=A) fun x hx => (ha x hx).continuousAt
  have idv := hu.divergence_integrable ha
  have iv := hu.value_integrable
  have pt (x) : realEnergy (principalRows A u x) ≤
      2 * realEnergy (divergenceRows A u x) + (2*L) * realEnergy (valueAt u x) := by
    by_cases hx : x ∈ U
    · rw [divergenceRows_split (ha x hx) hu.smooth]
      apply (realEnergy_split _ _).trans
      apply add_le_add le_rfl
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (lower x hx _) (by norm_num)
    have z : ∀ j, x ∉ tsupport (u j) := fun j hj => hx (hu.inside j hj)
    rw [divergenceRows_off A z]
    simp [principalRows,firstJetAt_zero z,realEnergy,jetAction,valueAt,
      fun j => image_eq_zero_of_notMem_tsupport (z j)]
  have e := integral_mono ip ((idv.const_mul 2).add (iv.const_mul (2*L))) pt
  rw [integral_add' (idv.const_mul 2) (iv.const_mul (2*L)),integral_const_mul,integral_const_mul] at e
  have nd := integral_nonneg (μ:=windowHaar) (f:=fun x => realEnergy (divergenceRows A u x))
    fun x => realEnergy_nonneg _
  have nv := integral_nonneg (μ:=windowHaar) (f:=fun x => realEnergy (valueAt u x))
    fun x => realEnergy_nonneg _
  apply (principal u hu).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [e,nv,mul_nonneg hl.le nd]

theorem chart_estimate_near (A : C2 → SystemMatrix) (p : C2)
    (ha : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ A x) {c : ℝ} (hc : 0 < c)
    (hr : RankOneBound (A p) c) :
    ∃ K : ℝ, 0 < K ∧ ∃ V ∈ 𝓝 p, ∀ U ⊆ V, ChartEstimate A U K := by
  have cp := ha.self_of_nhds
  have var := jet_freeze_near A p cp.continuousAt c hc
  let b := ‖jetCoefficientDerivative A p‖ + 1
  obtain ⟨L,hl,low⟩ := lowerJet_bound b
  have bound : ∀ᶠ x in 𝓝 p, ‖jetCoefficientDerivative A x‖ < b :=
    (jetCoefficientDerivative_cont cp).norm.eventually_lt continuousAt_const
      (lt_add_one _)
  let V := {x | ContDiffAt ℝ ∞ A x ∧ ‖jetCoefficientDerivative A x‖ < b ∧
    ∀ J : FirstJet, c * realEnergy (jetAction (A p) J) ≤
      (1/2)*realEnergy J + 2*c*realEnergy (jetAction (A x) J)}
  refine ⟨4*c*(2+2*L),by positivity,V,ha.and (bound.and var),?_⟩
  intro U sub
  apply chart_estimate_of_principal A U (fun _ hx => (sub hx).1) (by positivity) hl
  · intro u hu
    exact local_principal_estimate A p hr U (fun _ hx => (sub hx).1.continuousAt)
      (fun _ hx => (sub hx).2.2) hu
  · intro x hx v
    exact low _ (sub hx).2.1.le v

theorem marked_chart_estimate (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (y : Resolved) :
    let F := M.atlas.frame y
    letI : Nonempty F.index.domain := ⟨F.parameter⟩
    ∃ (H : GaugeFrame) (U : Set C2) (K : ℝ),
      IsOpen U ∧ F.parameter.val ∈ U ∧ U ⊆ M.chartPatch F.index ∧ 0 < K ∧
      (∀ x ∈ U, ∀ ξ a, M.fluxMatrixRow g H F.index x ξ (covChart a F.index x) =
        chartFluxPair (M.dualFlux g a) F.index x ξ) ∧
      ChartEstimate (M.firstOrderMatrix g H F.index) U K := by
  intro F
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨H,coeff⟩ := M.fluxMatrix_near g F
  obtain ⟨c,hc,ell⟩ := M.firstOrderMatrix_bound h g H F coeff.self_of_nhds
  let A := M.firstOrderMatrix g H F.index
  have sm : ∀ᶠ x in 𝓝 F.parameter.val, ContDiffAt ℝ ∞ A x := by
    filter_upwards [F.index.domain_open.mem_nhds F.parameter.property] with x hx
    exact (M.firstOrderMatrix_smooth h g H F.index).contDiffAt (F.index.domain_open.mem_nhds hx)
  obtain ⟨K,hk,V,hv,est⟩ := chart_estimate_near A F.parameter.val sm hc ell
  have patch : M.chartPatch F.index ∈ 𝓝 F.parameter.val :=
    (M.chartPatch_open F.index).mem_nhds (M.chartPatch_center y)
  obtain ⟨U,sub,op,ctr⟩ := mem_nhds_iff.mp (inter_mem patch (inter_mem hv coeff))
  exact ⟨H,U,K,op,ctr,fun _ hx => (sub hx).1,hk,fun _ hx => (sub hx).2.2,
    est U (fun _ hx => (sub hx).2.1)⟩

end Ricci5.Kummer.Forms.IndependentMarking
