import Ricci5.KummerOrbitCommutator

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


def RowBounds (K : Set C2) (L : Set RowJetData) (P : C2 → WedgeRows) (W : ℝ) : Prop :=
  MapsTo (rowJet P) K L ∧ (∀ x ∈ K, ContDiffAt ℝ ∞ P x) ∧
  ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ∀ x ∈ K, ‖jetList l P x‖^2 ≤ W

theorem RowBounds.restrict {K K' : Set C2} {L : Set RowJetData} {P : C2 → WedgeRows} {W : ℝ}
    (bd : RowBounds K L P W) (inc : K' ⊆ K) : RowBounds K' L P W :=
  ⟨fun _ hx => bd.1 (inc hx),fun x hx => bd.2.1 x (inc hx),
    fun l hs ne len x hx => bd.2.2 l hs ne len x (inc hx)⟩

theorem mass_le_plain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ} (hc : Continuous χ) (one : ∀ x, |χ x| ≤ 1)
    {B : C2 → E} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) :
    massOf K χ B ≤ ∫ x in K, ‖B x‖^2 ∂windowHaar := by
  have bi : IntegrableOn (fun x => ‖B x‖^2) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((sm x hx).continuousAt.norm.pow 2).continuousWithinAt
  apply setIntegral_mono_on (mass_integrable hk hc sm) bi hk.measurableSet
  intro x _
  exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_one₀ (abs_nonneg _) (one x) (n:=2))

theorem variable_cut {L : Set RowJetData} (hl : IsCompact L) (kn : ∀ z ∈ L, negativeKernel z.1)
    {W : ℝ} (wp : 0 ≤ W) {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K) (one : ∀ x, |χ x| ≤ 1) :
    ∃ H : ℝ, 0 < H ∧ ∀ {U : Set C2}, IsOpen U → K ⊆ U →
    ∀ {P : C2 → WedgeRows}, RowBounds K L P W →
    ∀ {F : C2 → Two}, FlatSystem 0 U F → ∀ {l : List C2}, Short l → l.length + 1 ≤ 8 →
    ∀ {v : C2}, ‖v‖ ≤ 1 → ∀ {A E : ℝ}, 0 ≤ A → 0 ≤ E →
    massOf K χ (jetList (l++[v]) (applyRows P F)) ≤ A →
    (∀ b : List C2, Short b → b.length ≤ l.length → (∫ x in K, ‖jetList b F x‖^2 ∂windowHaar) ≤ E) →
    massOf K χ (jetList (l++[v]) F) ≤ H*(A+E) := by
  obtain ⟨H,hp,bd⟩ := weighted_caccioppoli hl kn hk hc sup
  refine ⟨H*(4^8 + 4^8*(4^8*W) + 1),by positivity,?_⟩
  intro U hu sub P rows F h l ls len v hv A E ap ep input prev
  have hl' : FlatSystem 0 U (jetList l F) := by rw [jet_two];exact h.mixed hu l
  have sm := fun x hx => (hl' x (sub hx)).1
  have ps := rows.2.1
  have fs := fun x hx => (h x (sub hx)).1
  have z := bd _ rows.1 ps _ sm (fun x hx => (hl' x (sub hx)).2.1) v hv
  have di : IntegrableOn (dCost χ v (applyRows P (jetList l F))) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx =>
      (dCost_cont hc v (apply_reg (ps x hx) (sm x hx))).continuousWithinAt
  have bi : IntegrableOn (fun x => ‖jetList l F x‖^2) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((sm x hx).continuousAt.norm.pow 2).continuousWithinAt
  have m := commute_mass hk hc.continuous ps fs ls hv (mul_nonneg wp ep) (by
    intro a b ha hb ne eq
    have al : 0 < a.length := List.length_pos_iff.mpr ne
    have bs := fun x hx => jet_smooth b (fs x hx)
    refine (mass_compare hk hc.continuous
      (fun x hx => apply_reg (jet_smooth a (ps x hx)) (bs x hx)) bs (D:=W) ?_).trans
      (mul_le_mul_of_nonneg_left ((mass_le_plain hk hc.continuous one bs).trans
        (prev b hb (by omega))) wp)
    intro x hx
    refine (pow_le_pow_left₀ (norm_nonneg _) ((jetList a P x).le_opNorm (jetList b F x)) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (rows.2.2 a ha ne (by omega) x hx) (sq_nonneg _))
  have pw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show l.length ≤ 8 by omega)
  have mc := m.trans (mul_le_mul pw (add_le_add input (mul_le_mul_of_nonneg_right pw (mul_nonneg wp ep)))
    (add_nonneg (massOf_nonneg _ _ _) (by positivity)) (by positivity))
  rw [jet_append]
  refine z.trans ?_
  erw [integral_add di bi]
  rw [mul_assoc H]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (add_le_add mc (prev l ls le_rfl)).trans ?_
  nlinarith only [ap,ep,mul_nonneg wp ap]

end Ricci5.Kummer.Forms.IndependentMarking
