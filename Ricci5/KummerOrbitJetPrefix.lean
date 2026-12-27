import Ricci5.KummerOrbitJetStep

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

theorem jet_mass_inner {r R : ℝ} (lt : r < R) {χ : C2 → ℝ} (hc : Continuous χ)
    (one : ∀ x ∈ closedBall (0:C2) r, χ x = 1)
    {B : C2 → ChartTriple} (sm : ∀ j x, x ∈ closedBall (0:C2) R → ContDiffAt ℝ ∞ (rowField B j) x)
    {n : ℕ} {D : ℝ} (bd : JetMassBound (closedBall 0 R) χ B n D) :
    EnergyJets r B n D := by
  intro l hs hl j
  have hi := mass_integrable (isCompact_closedBall _ _) hc (fun x hx => jet_smooth l (sm j x hx))
  refine le_trans (le_of_eq ?_) ((setIntegral_mono_set hi
    (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Eventually.of_forall (closedBall_subset_closedBall lt.le))).trans (bd l hs hl j))
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  simp [one x hx]

theorem chain_bound (P : WedgeRows) (kn : negativeKernel P) {m : ℕ} (hm : m ≤ 8)
    {r : ℝ} (hr : 0 < r) (lt : r < 3/2) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ {U : Set C2}, IsOpen U → closedBall (0:C2) (3/2) ⊆ U →
    ∀ (B : ℕ → C2 → ChartTriple), B 0 = 0 →
    ∀ (N : ℕ), (∀ j < N, WindowStep P U (B j) (B (j+1))) →
    ∀ E : ℝ, 0 ≤ E → (∀ j ≤ N, ∀ t : ℝ, 0 < t → t < 3/2 → EnergyJets t (B j) 0 E) →
    (∀ j < N, JetSmall (closedBall 0 (3/2)) (B j) ε) →
    ∀ j ≤ N, EnergyJets r (B j) m (C*E) := by
  induction m generalizing r with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro U hu sub B z N step E ep init low j hj
    rw [one_mul]
    exact init j hj r hr lt
  | succ m ih =>
    let R := (r + 3/2)/2
    have rt : r < R := by unfold R;linarith
    have tr : R < 3/2 := by unfold R;linarith
    let K := closedBall (0:C2) R
    let χ : ContDiffBump (0:C2) := ⟨(r+R)/2,R,by linarith,by linarith⟩
    have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
    have one (x) (hx : x ∈ closedBall (0:C2) r) : χ x = 1 :=
      χ.one_of_mem_closedBall (closedBall_subset_closedBall
        (by change r ≤ (r+R)/2;linarith) hx)
    obtain ⟨G,δ,gp,dp,prev⟩ := ih (by omega) (hr.trans rt) tr
    obtain ⟨H,hp,est⟩ := jet_step P kn hc (show tsupport (χ : C2 → ℝ) ⊆ K from χ.tsupport_eq.subset)
      (fun x => by rw [abs_of_nonneg χ.nonneg];exact χ.le_one)
    have hp' := zero_lt_one.trans_le hp
    have pp := productCost_nonneg
    let ε := min δ (1/(2*H*(1+productCost)))
    have sp : 0 < ε := by unfold ε;positivity
    have tiny : H*productCost*ε ≤ 1/2 := by
      have b := (le_div_iff₀ (by positivity : 0 < 2*H*(1+productCost))).mp
        (show ε ≤ 1/(2*H*(1+productCost)) from min_le_right _ _)
      linarith only [b,mul_pos sp hp']
    refine ⟨2*H*G,ε,by positivity,sp,?_⟩
    intro U hu sub B z N step E ep init low j hj
    have a := prev hu sub B z N step E ep init (fun i hi l hs hl x hx =>
      (low i hi l hs hl x hx).trans (min_le_left _ _))
    have inc : K ⊆ closedBall (0:C2) (3/2) := closedBall_subset_closedBall tr.le
    have small (i) (hi : i < N) : JetSmall K (B i) ε :=
      fun l hs hl x hx => low i hi l hs hl x (inc hx)
    have reg (i) (hi : i ≤ N) (u) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (rowField (B i) u) x := by
      cases i with
      | zero => rw [z];exact contDiffAt_const
      | succ i => exact ((step i hi).2.1 u x (sub (inc hx))).1
    let D := 2*H*G*E
    have dn : 0 ≤ D := by unfold D;positivity
    have all (i) (hi : i ≤ N) : JetMassBound K χ (B i) (m+1) D := by
      induction i with
      | zero =>
        rw [z]
        intro l _ _ k
        rw [show rowField 0 k = 0 from rfl,jet_zero]
        simpa [massOf] using dn
      | succ i hi' =>
        have u := est hu (inc.trans sub) (step i hi) hm sp.le dn (mul_nonneg gp.le ep)
          (small i hi) (hi' (by omega)) (a (i+1) hi)
        have bound : H * (productCost * ε * D + G * E) ≤ D := by
          have eq : 2 * H * (G * E) = D := by unfold D;ring
          linarith only [mul_le_mul_of_nonneg_right tiny dn,eq]
        exact fun l hs hl k => (u l hs hl k).trans bound
    exact jet_mass_inner rt hc.continuous one (reg j hj) (all j hj)

end Ricci5.Kummer.Forms.IndependentMarking
