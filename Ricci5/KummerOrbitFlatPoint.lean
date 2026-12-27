import Ricci5.KummerOrbitSliceControl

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

theorem flat_point (P : WedgeRows) (kn : negativeKernel P) :
    ∃ H : ℝ, 0 < H ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) 1 ⊆ U →
      ∀ (B : C2 → Two), FlatSystem P U B → ‖B 0‖^2 ≤ H * ballEnergy 1 B := by
  obtain ⟨l,D,_,dp,test⟩ := slice_four
  let χ : ContDiffBump (0:C2) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall (0:C2) (1/2) := χ.tsupport_eq.subset
  have lt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨C,cp,bd⟩ := mixed_cut_bound P kn l (by norm_num) lt hc sup
  refine ⟨(D*C)^2,by positivity,?_⟩
  intro U hu sub B h
  have hb := mixed_cut_regular [] hc sup (B:=B) (fun x hx =>
    (h x (sub (closedBall_subset_closedBall lt.le hx))).1)
  let F := (χ : C2 → ℝ) • B
  let I := ∫ x, ‖mixedTwo l F x‖ ∂windowHaar
  have e : F 0 = B 0 := by
    change χ 0 • B 0 = _
    rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),one_smul]
  have le : ‖B 0‖ ≤ D*I := by
    have z := test F hb.1 hb.2
    rw [e] at z
    exact z
  let a := ‖B 0‖/(D*C)
  have ap : 0 ≤ a := by unfold a;positivity
  have up : 2*a*I ≤ C*(a^2+ballEnergy 1 B) := bd U hu sub B h a ap
  have id : a*(D*C) = ‖B 0‖ := div_mul_cancel₀ _ (by positivity)
  have lb : a*C ≤ I := by
    apply le_of_mul_le_mul_left _ dp
    rw [←mul_assoc,mul_comm D a,mul_assoc,id]
    exact le
  have aa : a^2 ≤ ballEnergy 1 B := by
    apply le_of_mul_le_mul_left _ cp
    linarith only [up,mul_le_mul_of_nonneg_left lb ap]
  rw [←id,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left aa (sq_nonneg _)

theorem FlatSystem.mixed {P : WedgeRows} {U : Set C2} {B : C2 → Two}
    (h : FlatSystem P U B) (hu : IsOpen U) (l : List C2) : FlatSystem P U (mixedTwo l B) := by
  induction l generalizing B with
  | nil => exact h
  | cons v l ih => exact ih (h.direction hu v)

def FirstWindowPoint (M : IndependentMarking) (b : SmoothPotentialTriple)
    (m : ℕ) (H : ℝ) : Prop :=
  ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ (j : Fin 3) (l : List C2), l.length = m → (∀ v ∈ l, ‖v‖ ≤ 1) →
      r^4 * ‖mixedTwo l (scaledExact (.window w) o r r (b.val j)) 0‖^2 ≤ H

theorem first_window_point :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → ∀ {g : GaugeMetric} {A : Mat} {b : SmoothPotentialTriple},
      M.SolvesBalanceStep g A originTriple b →
      ∀ {m : ℕ} {D : ℝ}, M.FirstWindowBound b m D → M.FirstWindowPoint b m (C*D) := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨1,one_pos,fun M => (ne ⟨M⟩).elim⟩
  obtain ⟨N⟩ := ne
  obtain ⟨C,cp,bd⟩ := flat_point _ (N.localRows_kernel (.window 0) 0)
  refine ⟨C,cp,?_⟩
  intro M p s h g A b eq m D bound w inst o r hr sub j l len dirs
  have hu := M.zoomDomain_open (.window w) o r r
  have sys := (eq.first_flat_system h N w o hr j).mixed hu l
  have le := bd _ hu ((closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans sub) _ sys
  refine (mul_le_mul_of_nonneg_left le (pow_pos hr 4).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound w o hr sub j l len dirs) cp.le

end Ricci5.Kummer.Forms.IndependentMarking
