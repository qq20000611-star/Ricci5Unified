import Ricci5.KummerOrbitVariableStep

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

theorem variable_jet_step {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {W : ℝ} (wp : 0 ≤ W) {R : ℝ}
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ closedBall (0:C2) R)
    (one : ∀ x, |χ x| ≤ 1) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {U : Set C2}, IsOpen U → closedBall (0:C2) R ⊆ U →
      ∀ {P : C2 → WedgeRows}, RowBounds (closedBall (0:C2) R) L P W →
      ∀ {F : Fin 3 → C2 → Period} {B Z : C2 → ChartTriple}, VariableStep P U F B Z →
      ∀ {n : ℕ}, n+1 ≤ 8 → ∀ {S D E : ℝ}, 0 ≤ S → 0 ≤ D → 0 ≤ E →
      JetSmall (closedBall 0 R) B S → JetMassBound (closedBall 0 R) χ B (n+1) D →
      EnergyJets R Z n E → SourceJets R F E →
      JetMassBound (closedBall 0 R) χ Z (n+1) (H * (productCost * S * D + E)) := by
  have hk := isCompact_closedBall (0:C2) R
  obtain ⟨H,hp,est⟩ := variable_cut hl kn wp hk hc sup one
  refine ⟨max 1 (3*H),le_max_left _ _,?_⟩
  intro U hu sub P rows F B Z eq n hn S D E sp dp ep low high prev src l hs hl j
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
    have nn : (l++[v]) ≠ [] := by simp
    have sm (x) (hx : x ∈ closedBall (0:C2) R) : ContDiffAt ℝ ∞ (F j) x := by
      obtain ⟨A,_,e⟩ := eq.2.2
      have b := eq.1 x (sub hx)
      exact ((apply_reg (rows.2.1 x hx) (eq.2.1 j x (sub hx)).1).add
        (A.contDiff.contDiffAt.comp x (bil_reg (crossRow j) b b))).congr_of_eventuallyEq (e j x (sub hx))
    have m := eq.bound hk sub rows.2.1 hc.continuous hs (len.trans_le hn) sp dp low
      (by rw [len];exact high) j
      ((mass_le_plain hk hc.continuous one (fun x hx => jet_smooth (l++[v]) (sm x hx))).trans
        (src j _ hs nn (len.trans_le hn)))
    have le : l.length = n := by simpa using len
    have a := est hu sub rows (eq.2.1 j) ls (by omega) hv (by positivity : 0 ≤ 2*E+2*(productCost*S*D))
      ep m (fun b hb bl => prev b hb (bl.trans le.le) j)
    refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right (1:ℝ) (3*H)) (by positivity)))
    linarith only [mul_nonneg hp.le (by positivity : 0 ≤ productCost*S*D)]

end Ricci5.Kummer.Forms.IndependentMarking
