import Ricci5.KummerOrbitRecenter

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

theorem chart_origin (i : ChartIndex) (o : C2) (r t : ℝ) :
    chartTriple i o r t originTriple = 0 := by
  have c : covChart 0 i = 0 := by simpa using covChart_sub 0 0 i
  have e (j) : scaledExact i o r t (originTriple.val j) = 0 := by
    funext x
    change liftTwo r t (dOne (covChart 0 i) (zoom o r t x)) = 0
    rw [c]
    convert map_zero (liftTwo r t) using 2
    ext z
    have hz : z = ![z 0,z 1] := by funext k;fin_cases k <;> rfl
    change dOne (fun _ : C2 => (0:Cot)) _ z = _
    rw [hz,dOne_apply (differentiableAt_const _)]
    simp
  funext x j
  exact congrFun (e j) x

def SmoothWindow (B : C2 → ChartTriple) (D : ℝ) : Prop :=
  EnergyJets 1 B 8 D ∧ ∀ l : List C2, Short l → l.length ≤ 4 → ‖jetList l B 0‖^2 ≤ D

theorem window_smoothing :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    ∀ {A : Mat}, A * intersection p * Aᵀ = 1 → ∀ {g : GaugeMetric}
    {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ N : ℕ, (∀ j < N, M.CenterBound (T^[j] originTriple) ε) →
    ∀ E : ℝ, 0 ≤ E →
    (∀ j ≤ N, ∀ t : ℝ, 0 < t → t < 3/2 →
      EnergyJets t (chartTriple (.window w) o r r (T^[j] originTriple)) 0 E) →
    SmoothWindow (chartTriple (.window w) o r r (T^[N] originTriple)) (C*E) := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨1,1,one_pos,one_pos,fun M => (ne ⟨M⟩).elim⟩
  obtain ⟨Q⟩ := ne
  let P := Q.localRows (.window 0) 0
  obtain ⟨H,ε,hp,ep,all⟩ := chain_bound P (Q.localRows_kernel _ _) (le_refl 8)
    one_pos (by norm_num)
  obtain ⟨D,dp,point⟩ := jets_point
  refine ⟨(1+D)*H,ε/65536,by positivity,by positivity,?_⟩
  intro M p s h A hn g T sol w inst o r hr sub N prev E en init
  let i := ChartIndex.window w
  let U := M.zoomDomain i o r r
  let B (j : ℕ) := chartTriple i o r r (T^[j] originTriple)
  have st (j : ℕ) (_ : j < N) : WindowStep P U (B j) (B (j+1)) := by
    unfold B
    rw [iterate_succ_apply']
    exact (sol _).window_step h hn Q w o hr
  have small (j : ℕ) (hj : j < N) : JetSmall (closedBall 0 (3/2)) (B j) ε := by
    have b := (prev j hj).local_small w o hr sub
    rwa [show 65536 * (ε/65536) = ε by ring] at b
  have hu := M.zoomDomain_open i o r r
  have inc := (closedBall_subset_closedBall (by norm_num : (3:ℝ)/2 ≤ 2)).trans sub
  have a := all hu inc B (chart_origin i o r r) N st E en init small N le_rfl
  refine ⟨fun l hs hl j => (a l hs hl j).trans ?_,?_⟩
  · nlinarith only [mul_nonneg dp.le (mul_nonneg hp.le en)]
  have reg (j) : FlatSystem 0 U (rowField (B N) j) := by
    cases N with
    | zero =>
      change FlatSystem 0 U (rowField (chartTriple i o r r originTriple) j)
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

theorem zero_energyJets (t : ℝ) {E : ℝ} (ep : 0 ≤ E) : EnergyJets t 0 0 E := by
  intro l _ _ j
  rw [show rowField 0 j = 0 from rfl,jet_zero]
  simpa [ballEnergy] using ep

end Ricci5.Kummer.Forms.IndependentMarking
