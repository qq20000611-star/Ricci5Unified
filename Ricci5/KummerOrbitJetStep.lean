import Ricci5.KummerOrbitFlatRelation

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

theorem cut_derivative (P : WedgeRows) (kn : negativeKernel P) {K : Set C2}
    (hk : IsCompact K) {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K) :
    ∃ H : ℝ, 0 < H ∧ ∀ {U : Set C2}, IsOpen U → K ⊆ U →
      ∀ {F : C2 → Two}, FlatSystem 0 U F → ∀ (l : List C2) (v : C2), ‖v‖ ≤ 1 →
        massOf K χ (jetList (l ++ [v]) F) ≤
          H * (massOf K χ (jetList (l ++ [v]) (P ∘ F)) +
            ∫ x in K, ‖jetList l F x‖^2 ∂windowHaar) := by
  let L : Set RowJetData := {(P,0)}
  have k : ∀ z ∈ L, negativeKernel z.1 := by
    intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact kn
  obtain ⟨H,hp,bd⟩ := weighted_caccioppoli isCompact_singleton k hk hc sup
  refine ⟨H,hp,?_⟩
  intro U hu sub F h l v hv
  have hl : FlatSystem 0 U (jetList l F) := by rw [jet_two]; exact h.mixed hu l
  have sm := fun x hx => (hl x (sub hx)).1
  have rows : MapsTo (rowJet (fun _ => P)) K L := by intro x _;simp [rowJet,L]
  have z := bd _ rows (fun _ _ => contDiffAt_const) _ sm
    (fun x hx => (hl x (sub hx)).2.1) v hv
  have di : IntegrableOn (dCost χ v (P ∘ jetList l F)) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx =>
      (dCost_cont hc v (P.contDiff.contDiffAt.comp x (sm x hx))).continuousWithinAt
  have bi : IntegrableOn (fun x => ‖jetList l F x‖^2) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((sm x hx).continuousAt.norm.pow 2).continuousWithinAt
  rw [jet_append,jet_append]
  refine z.trans_eq ?_
  congr 1
  erw [integral_add di bi]
  congr 1
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  have ge : P ∘ jetList l F =ᶠ[𝓝 x] jetList l (P ∘ F) := by
    filter_upwards [hu.mem_nhds (sub hx)] with y hy
    exact (jet_linear l P (h y hy).1).symm
  change (χ x)^2 * ‖fderiv ℝ (P ∘ jetList l F) x v‖^2 =
    (χ x)^2 * ‖fderiv ℝ (jetList l (P ∘ F)) x v‖^2
  rw [ge.fderiv_eq]

def EnergyJets (r : ℝ) (B : C2 → ChartTriple) (n : ℕ) (D : ℝ) : Prop :=
  ∀ l : List C2, Short l → l.length ≤ n → ∀ j,
    ballEnergy r (jetList l (rowField B j)) ≤ D

theorem jet_step (P : WedgeRows) (kn : negativeKernel P) {R : ℝ}
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ closedBall (0:C2) R)
    (one : ∀ x, |χ x| ≤ 1) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {U : Set C2}, IsOpen U → closedBall (0:C2) R ⊆ U →
      ∀ {B Z : C2 → ChartTriple}, WindowStep P U B Z →
      ∀ {n : ℕ}, n+1 ≤ 8 → ∀ {S D E : ℝ}, 0 ≤ S → 0 ≤ D → 0 ≤ E →
      JetSmall (closedBall 0 R) B S → JetMassBound (closedBall 0 R) χ B (n+1) D →
      EnergyJets R Z n E →
      JetMassBound (closedBall 0 R) χ Z (n+1) (H * (productCost * S * D + E)) := by
  have hk := isCompact_closedBall (0:C2) R
  obtain ⟨H,hp,est⟩ := cut_derivative P kn hk hc sup
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro U hu sub B Z eq n hn S D E sp dp ep low high prev l hs hl j
  have pp := productCost_nonneg
  by_cases hh : l.length ≤ n
  · have sm := fun x hx => jet_smooth l (eq.2.1 j x (sub hx)).1
    have bi : IntegrableOn (fun x => ‖jetList l (rowField Z j) x‖^2) (closedBall (0:C2) R) windowHaar :=
      ContinuousOn.integrableOn_compact hk fun x hx => ((sm x hx).continuousAt.norm.pow 2).continuousWithinAt
    refine le_trans ?_ ((prev l hs hh j).trans ((le_add_of_nonneg_left
      (by positivity : 0 ≤ productCost*S*D)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))))
    apply setIntegral_mono_on (mass_integrable hk hc.continuous sm) bi hk.measurableSet
    intro x _
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_one₀ (abs_nonneg _) (one x) (n:=2))
  induction l using List.reverseRecOn with
  | nil => simp at hh
  | append_singleton l v _ =>
    have len : (l ++ [v]).length = n+1 := by omega
    have ls : Short l := fun u h => hs u (by simp [h])
    have hv := hs v (by simp)
    have m := eq.bound hk sub hc.continuous hs (by simp) (len.trans_le hn) sp dp low
      (by rw [len];exact high) j
    exact (est hu sub (eq.2.1 j) l v hv).trans
      (mul_le_mul (le_max_right _ _) (add_le_add m (prev l ls (by simp at len;omega) j))
        (add_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (integral_nonneg fun _ => sq_nonneg _)) (le_max_of_le_left zero_le_one))

end Ricci5.Kummer.Forms.IndependentMarking
