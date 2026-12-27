import Ricci5.KummerOrbitRegularPatch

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

def PatchCenter (M : IndependentMarking) (A : Mat) (L : Set RowJetData) (W D : ℝ)
    (b : SmoothPotentialTriple) (S : ℝ) : Prop :=
  ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ}, 0 < r → 0 < t →
  M.RegularPatch A L W D i o r t →
  ∀ l : List C2, Short l → l.length ≤ 4 → ‖jetList l (chartTriple i o r t b) 0‖^2 ≤ S

theorem PatchCenter.local_small {M : IndependentMarking} {A : Mat} {L : Set RowJetData}
    {W D : ℝ} {b : SmoothPotentialTriple} {S : ℝ} (h : M.PatchCenter A L W D b S)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (p : M.RegularPatch A L W D i o r t) :
    JetSmall (closedBall 0 (3/2)) (chartTriple i o r t b) (65536*S) := by
  intro l hs hl x hx
  let c : ℝ := 1/4
  have cp : 0 < c := by norm_num [c]
  have z := h i _ (mul_pos hr cp) (mul_pos ht cp) (p.shrink hx) l hs hl
  have dx : zoom o r t x ∈ i.domain :=
    i.chart_target ▸ (p.1 (closedBall_subset_closedBall (by norm_num : (3:ℝ)/2 ≤ 2) hx)).1
  rw [nested_triple _ _ _ _ _ cp,jet_zoom l x c (chartTriple_smooth b dx),
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at z
  have pw : (c^4)^2 ≤ (c^l.length)^2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one cp.le (by norm_num [c]) hl) _
  have le := (mul_le_mul_of_nonneg_right pw (sq_nonneg _)).trans z
  unfold c at le
  linarith only [le]

theorem patch_smoothing {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {W : ℝ} (wp : 0 ≤ W) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (M : IndependentMarking) {p : Labels} {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    ∀ (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t D : ℝ}, 0 < r → 0 < t →
    M.RegularPatch A L W D i o r t →
    ∀ N : ℕ, (∀ j < N, M.PatchCenter A L W D (T^[j] originTriple) ε) →
    ∀ E : ℝ, 0 ≤ E →
    (∀ j ≤ N, ∀ u : ℝ, 0 < u → u < 3/2 →
      EnergyJets u (chartTriple i o r t (T^[j] originTriple)) 0 E) →
    (∀ u : ℝ, 0 < u → u < 3/2 → SourceJets u (M.zoomSeed i o r t A) E) →
    SmoothWindow (chartTriple i o r t (T^[N] originTriple)) (C*E) := by
  obtain ⟨H,ε,h1,ep,all⟩ := variable_chain hl kn wp (le_refl 8) one_pos (by norm_num)
  have hp := zero_lt_one.trans_le h1
  obtain ⟨V,vp,point⟩ := jets_point
  refine ⟨(1+V)*H,ε/65536,by positivity,by positivity,?_⟩
  intro M p A hn g T sol i inst o r t D hr ht patch N prev E en init src
  let U := M.zoomDomain i o r t
  let B (j : ℕ) := chartTriple i o r t (T^[j] originTriple)
  have st (j : ℕ) (_ : j < N) : VariableStep (M.scaledRows i o r t) U (M.zoomSeed i o r t A)
      (B j) (B (j+1)) := by
    unfold B
    rw [iterate_succ_apply']
    exact (sol _).variable_step hn i o hr ht
  have small (j : ℕ) (hj : j < N) : JetSmall (closedBall 0 (3/2)) (B j) ε := by
    have b := (prev j hj).local_small i o hr ht patch
    rwa [show 65536 * (ε/65536) = ε by ring] at b
  have hu := M.zoomDomain_open i o r t
  have sub := patch.1
  have inc := closedBall_subset_closedBall (x:=(0:C2)) (by norm_num : (3:ℝ)/2 ≤ 2)
  have a := all hu (inc.trans sub) (patch.2.1.1.restrict inc) B (chart_origin i o r t)
    N st E en init src small N le_rfl
  refine ⟨fun l hs hl j => (a l hs hl j).trans ?_,?_⟩
  · nlinarith only [mul_nonneg vp.le (mul_nonneg hp.le en)]
  have reg (j) : FlatSystem 0 U (rowField (B N) j) := by
    cases N with
    | zero =>
      change FlatSystem 0 U (rowField (chartTriple i o r t originTriple) j)
      rw [chart_origin]
      intro x _
      refine ⟨contDiffAt_const,?_,fderiv_const_apply (0:Period)⟩
      rw [show rowField 0 j = 0 from rfl]
      simp [extDeriv]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    | succ k => exact (st k (Nat.lt_succ_self k)).2.1 j
  intro l hs hl
  have e := point U hu ((closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans sub)
    _ reg _ (mul_nonneg hp.le en) a l hs hl
  exact e.trans (by nlinarith only [mul_nonneg hp.le en])


end Ricci5.Kummer.Forms.IndependentMarking
