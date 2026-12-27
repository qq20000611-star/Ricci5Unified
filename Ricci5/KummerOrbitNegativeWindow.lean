import Ricci5.KummerOrbitWindowPrefix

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

theorem window_negative :
    ∃ F : ℝ, 0 < F ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose →
    ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ b : SmoothPotentialTriple,
    M.negativeTotal b ((ChartIndex.window w).chart.symm o) ≤
      F * ‖chartTriple (.window w) o r r b 0‖^2 := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨1,one_pos,fun M => (ne ⟨M⟩).elim⟩
  obtain ⟨N⟩ := ne
  let P := N.localRows (.window 0) 0
  let Z := ∑ j : Fin 3, bilinearSize (crossRow j)
  have zp : 0 ≤ Z := Finset.sum_nonneg fun _ _ => bilinearSize_nonneg _
  let D := 1 + 6*‖P‖^2 + Z
  refine ⟨3*D,by unfold D;positivity,?_⟩
  intro M p s h det w inst o r hr sub b
  let i := ChartIndex.window w
  let y := i.chart.symm o
  let B := chartTriple i o r r b 0
  have hx := sub (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 2))
  have pair (j : Fin 3) : P (B j) = M.pairedDerivative (b.val j) y ∧
      formPf (B j) = M.exactSquare (b.val j) y := by
    have a := M.scaled_frame_id hr hr hx (b.property j)
    have e : M.scaledRows i o r r 0 = P := congrArg Prod.fst (flat_row_jet M N w o 0 hr)
    have ac : Complex.normSq i.areaCoefficient = 1 := by simp [i,ChartIndex.areaCoefficient]
    have z : zoom o r r 0 = o := by simp [zoom]
    dsimp only at a
    rw [e,ac,one_mul,z] at a
    exact a
  have row (j : Fin 3) : M.negativeEnergy (b.val j) y ≤ D * ‖B‖^2 := by
    have c (k : Fin 3) :
        M.pairedDerivative (b.val j) y k * M.pairedDerivative (b.val j) y k ≤ ‖P‖^2 * ‖B‖^2 := by
      rw [←(pair j).1,←sq,←sq_abs,←Real.norm_eq_abs,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ k).trans
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm B j) (norm_nonneg _)))) 2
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
    linarith only [d,c 0,c 1,c 2,(abs_le.mp q).1,mul_nonneg zp (sq_nonneg ‖B‖),sq_nonneg ‖B‖]
  rw [negativeTotal,Fin.sum_univ_three]
  change _ ≤ 3*D*‖B‖^2
  linarith only [row 0,row 1,row 2]

def OuterWindow (M : IndependentMarking) (R θ : ℝ) (y : Resolved) : Prop :=
  R ≤ radiusAt (R^8) y ∧
  ∃ (w : Torus) (_ : Nonempty (ChartIndex.window w).domain) (o : C2),
    let i := ChartIndex.window w
    let r := θ * radiusAt (R^8) y
    i.chart.symm o = y ∧ closedBall (0:C2) 2 ⊆ M.zoomDomain i o r r

end Ricci5.Kummer.Forms.IndependentMarking
