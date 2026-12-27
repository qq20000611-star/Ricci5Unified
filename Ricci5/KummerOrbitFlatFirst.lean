import Ricci5.KummerOrbitFlatMixed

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

def FirstWindowBound (M : IndependentMarking) (b : SmoothPotentialTriple)
    (m : ℕ) (H : ℝ) : Prop :=
  ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ (j : Fin 3) (l : List C2), l.length = m → (∀ v ∈ l, ‖v‖ ≤ 1) →
      r^4 * ballEnergy 1 (mixedTwo l (scaledExact (.window w) o r r (b.val j))) ≤ H

theorem first_window_estimate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → M.densityClose → ∀ {g : GaugeMetric} {A : Mat} {b : SmoothPotentialTriple},
      M.SolvesBalanceStep g A originTriple b →
      M.FirstWindowBound b m (C * M.energyGap b originTriple) := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨1,one_pos,fun M => (ne ⟨M⟩).elim⟩
  obtain ⟨N⟩ := ne
  let P := N.localRows (.window 0) 0
  let J : Set RowJetData := {(P,0)}
  have hj : IsCompact J := isCompact_singleton
  have kn : ∀ z ∈ J, negativeKernel z.1 := by
    intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact N.localRows_kernel _ _
  obtain ⟨G,gp,bd⟩ := uniform_field_mass hj kn
  obtain ⟨D,dp,est⟩ := flat_mixed_estimate P (N.localRows_kernel _ _) m one_pos
    (by norm_num : (1:ℝ) < 2)
  refine ⟨D*G,by positivity,?_⟩
  intro M p s h det g A b eq w inst o r hr sub j l len dirs
  let i := ChartIndex.window w
  let U := M.zoomDomain i o r r
  let K := closedBall (0:C2) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  have rows : MapsTo (rowJet (M.scaledRows i o r r)) K J := fun x _ =>
    mem_singleton_iff.mpr (flat_row_jet M N w o x hr)
  let B := fun k => scaledExact i o r r (b.val k)
  have sys (k) : FlatSystem P U (B k) := eq.first_flat_system h N w o hr k
  have le := est U (M.zoomDomain_open i o r r) sub (B j) (sys j) l len dirs
  have integ (k) (_ : k ∈ Finset.univ) : IntegrableOn (fun x => ‖B k x‖^2) K windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx =>
      ((sys k x (sub hx)).1.continuousAt.norm.pow 2).continuousWithinAt
  have cmp : ballEnergy 2 (B j) ≤ fieldMass i o r r K b :=
    integral_mono (integ j (Finset.mem_univ _)) (integrable_finsetSum _ integ) fun x =>
      Finset.single_le_sum (f:=fun k => ‖B k x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have field := bd M h det i o hr hr hk sub rows b
  refine (mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left cmp dp.le))
    (pow_pos hr 4).le).trans ?_
  rw [show r^4 = (r*r)^2 by ring,mul_left_comm,mul_assoc D G]
  exact mul_le_mul_of_nonneg_left field dp.le

def exteriorCut : ContDiffBump (0:C2) := ⟨3/2,2,by norm_num,by norm_num⟩

theorem exteriorCut_one {x : C2} (hx : x ∈ closedBall (0:C2) 1) : exteriorCut x = 1 :=
  (exteriorCut.eventuallyEq_one_of_mem_ball
    (closedBall_subset_ball (by change (1:ℝ) < 3/2;norm_num) hx)).self_of_nhds

theorem all_first_windows :
    ∃ H : ℕ → ℝ, (∀ m, 0 < H m) ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → M.densityClose → ∀ {g : GaugeMetric} {A : Mat} {b : SmoothPotentialTriple},
      M.SolvesBalanceStep g A originTriple b →
      ∀ {D : ℝ}, M.energyGap b originTriple ≤ D → ∀ m, M.FirstWindowBound b m (H m * D) := by
  choose H hp est using first_window_estimate
  refine ⟨H,hp,?_⟩
  intro M p s h det g A b eq D bd m w inst o r hr sub j l len dirs
  exact (est m M h det eq w o hr sub j l len dirs).trans
    (mul_le_mul_of_nonneg_left bd (hp m).le)

end Ricci5.Kummer.Forms.IndependentMarking
