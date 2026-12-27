import Ricci5.KummerOrbitPatchPrefix

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 350000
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

theorem cap_pair_bound {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) (b : SmoothPotentialTriple) (y : Resolved)
    (P : WedgeRows) (B : ChartTriple) {V : ℝ} (pb : ‖P‖ ≤ V)
    (pair : ∀ j : Fin 3, P (B j) = M.pairedDerivative (b.val j) y ∧
      formPf (B j) = 1/4 * M.exactSquare (b.val j) y) :
    M.negativeTotal b y ≤ 3*(1+6*V^2+2*(∑ j : Fin 3, bilinearSize (crossRow j)))*‖B‖^2 := by
  let Z := ∑ j : Fin 3, bilinearSize (crossRow j)
  have zp : 0 ≤ Z := Finset.sum_nonneg fun _ _ => bilinearSize_nonneg _
  let D := 1 + 6*V^2 + 2*Z
  have row (j : Fin 3) : M.negativeEnergy (b.val j) y ≤ D * ‖B‖^2 := by
    have c (k : Fin 3) :
        M.pairedDerivative (b.val j) y k * M.pairedDerivative (b.val j) y k ≤ ‖P‖^2 * ‖B‖^2 := by
      rw [←(pair j).1,←sq,←sq_abs,←Real.norm_eq_abs,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ k).trans
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm B j) (norm_nonneg _)))) 2
    have cx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg P) pb 2) (sq_nonneg ‖B‖)
    have d := (M.energy_window h (b.val j) y (det y) le_rfl).2
    rw [rowEnergy,dotProduct,Fin.sum_univ_three] at d
    have wj : bilinearSize (crossRow j) ≤ Z := Finset.single_le_sum
      (f:=fun k => bilinearSize (crossRow k)) (fun _ _ => bilinearSize_nonneg _) (Finset.mem_univ j)
    have q : |formPfCross (B j) (B j)| ≤ Z * ‖B‖^2 := by
      rw [←Real.norm_eq_abs,sq,←mul_assoc]
      exact (norm_le_pi_norm (crossRow j B B) j).trans (((crossRow j).le_opNorm₂ B B).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right wj (norm_nonneg _)) (norm_nonneg _)))
    rw [cross_diagonal,(pair j).2,←M.energy_split h (b.property j)] at q
    unfold D
    linarith only [cx,d,c 0,c 1,c 2,(abs_le.mp q).1,mul_nonneg zp (sq_nonneg ‖B‖),sq_nonneg ‖B‖]
  rw [negativeTotal,Fin.sum_univ_three]
  change _ ≤ 3*D*‖B‖^2
  linarith only [row 0,row 1,row 2]



theorem fst_bound {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace F]
    {S : Set ((E →L[ℝ] G) × F)} (h : IsCompact S) : ∃ C, ∀ z ∈ S, ‖z.1‖ ≤ C :=
  h.exists_bound_of_continuousOn (f:=Prod.fst) continuous_fst.continuousOn

theorem rowJet_norm_bound {L : Set RowJetData} (hl : IsCompact L) : ∃ C, ∀ z ∈ L, ‖z.1‖ ≤ C :=
  fst_bound (E:=Two) (G:=Period) (F:=C2 →L[ℝ] WedgeRows) hl

theorem cap_density (V : ℝ) :
    ∃ F : ℝ, 0 < F ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose →
    ∀ (c : Tip) (u : Bool) [Nonempty (ChartIndex.cap c u).domain] (q : affineDomain)
      {r t : ℝ}, 0 < r → 0 < t →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.cap c u) q.val r t →
    ‖M.scaledRows (.cap c u) q.val r t 0‖ ≤ V →
    ∀ b : SmoothPotentialTriple,
    M.negativeTotal b (chartParam c u q) ≤ F * ‖chartTriple (.cap c u) q.val r t b 0‖^2 := by
  let Z := ∑ j : Fin 3, bilinearSize (crossRow j)
  have zp : 0 ≤ Z := Finset.sum_nonneg fun _ _ => bilinearSize_nonneg _
  let D := 1 + 6*V^2 + 2*Z
  refine ⟨3*D,by unfold D;positivity,?_⟩
  intro M p s h det c u inst q r t hr ht sub rows b
  let i := ChartIndex.cap c u
  let y := chartParam c u q
  let B := chartTriple i q.val r t b 0
  let P := M.scaledRows i q.val r t 0
  have pb : ‖P‖ ≤ V := rows
  have hx := sub (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 2))
  have pair (j : Fin 3) : P (B j) = M.pairedDerivative (b.val j) y ∧
      formPf (B j) = 1/4 * M.exactSquare (b.val j) y := by
    have a := M.scaled_frame_id hr ht hx (b.property j)
    have ac : Complex.normSq i.areaCoefficient = 1/4 := by
      unfold i
      cases u <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
    have z : zoom q.val r t 0 = q.val := by simp [zoom]
    have eq : i.chart.symm q.val = y := i.chart_symm_param q
    dsimp only at a
    rw [ac,z,eq] at a
    exact a
  exact cap_pair_bound h det b y P B pb pair

end Ricci5.Kummer.Forms.IndependentMarking
