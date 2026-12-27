import Ricci5.KummerOrbitVariableJets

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

theorem variable_chain {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {W : ℝ} (wp : 0 ≤ W) {m : ℕ} (hm : m ≤ 8)
    {r : ℝ} (hr : 0 < r) (lt : r < 3/2) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {U : Set C2}, IsOpen U → closedBall (0:C2) (3/2) ⊆ U →
    ∀ {P : C2 → WedgeRows}, RowBounds (closedBall (0:C2) (3/2)) L P W →
    ∀ {F : Fin 3 → C2 → Period}, ∀ (B : ℕ → C2 → ChartTriple), B 0 = 0 →
    ∀ (N : ℕ), (∀ j < N, VariableStep P U F (B j) (B (j+1))) →
    ∀ E : ℝ, 0 ≤ E → (∀ j ≤ N, ∀ t : ℝ, 0 < t → t < 3/2 → EnergyJets t (B j) 0 E) →
    (∀ t : ℝ, 0 < t → t < 3/2 → SourceJets t F E) →
    (∀ j < N, JetSmall (closedBall 0 (3/2)) (B j) ε) →
    ∀ j ≤ N, EnergyJets r (B j) m (C*E) := by
  induction m generalizing r with
  | zero =>
    refine ⟨1,1,le_rfl,one_pos,?_⟩
    intro U hu sub P rows F B z N step E ep init src low j hj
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
    obtain ⟨G,δ,g1,dp,prev⟩ := ih (by omega) (hr.trans rt) tr
    have gp := zero_lt_one.trans_le g1
    obtain ⟨H,hp,est⟩ := variable_jet_step hl kn wp hc (show tsupport (χ : C2 → ℝ) ⊆ K from χ.tsupport_eq.subset)
      (fun x => by rw [abs_of_nonneg χ.nonneg];exact χ.le_one)
    have hp' := zero_lt_one.trans_le hp
    have pp := productCost_nonneg
    let ε := min δ (1/(2*H*(1+productCost)))
    have sp : 0 < ε := by unfold ε;positivity
    have tiny : H*productCost*ε ≤ 1/2 := by
      have b := (le_div_iff₀ (by positivity : 0 < 2*H*(1+productCost))).mp
        (show ε ≤ 1/(2*H*(1+productCost)) from min_le_right _ _)
      linarith only [b,mul_pos sp hp']
    refine ⟨2*H*G,ε,by nlinarith only [g1,hp,mul_le_mul hp g1 zero_le_one hp'.le],sp,?_⟩
    intro U hu sub P rows F B z N step E ep init src low j hj
    have a := prev hu sub rows B z N step E ep init src (fun i hi l hs hl x hx =>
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
        have u := est hu (inc.trans sub) (rows.restrict inc) (step i hi) hm sp.le dn (mul_nonneg gp.le ep)
          (small i hi) (hi' (by omega)) (a (i+1) hi) (fun u l hs ne len =>
            (src R (hr.trans rt) tr u l hs ne len).trans (le_mul_of_one_le_left ep g1))
        have bound : H * (productCost * ε * D + G * E) ≤ D := by
          have eq : 2 * H * (G * E) = D := by unfold D;ring
          linarith only [mul_le_mul_of_nonneg_right tiny dn,eq]
        exact fun l hs hl k => (u l hs hl k).trans bound
    exact jet_mass_inner rt hc.continuous one (reg j hj) (all j hj)


end Ricci5.Kummer.Forms.IndependentMarking
