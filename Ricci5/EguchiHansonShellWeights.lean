import Ricci5.EguchiHansonShellIntegral

/-! Scale cancellation for the source, moving tests, adjoint error,
and cutoff commutator in the projected equation of Appendix A3. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}

variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α Q W : ℝ}

variable {j : ℕ} {C X : ℝ} {e : DyadicError} {n : ℕ}

def cost (C : ℝ) := 2*C^2*volumeFactor

theorem cost_nn (C : ℝ) : 0≤cost C := by
  unfold cost
  have := volumeFactor_pos
  positivity

abbrev Weighted (ha : 0<a) (S : Set P) (α : ℝ) (j : ℕ) (C Q W : ℝ) :=
  Interaction ha S α j (C*Q/(shellRadius a j)^4) (C*W)

theorem weighted_bound (p : Weighted ha S α j C Q W)
    (hC : 0≤C) (hq : 0≤Q) (hw : 0≤W) :
    BoxBound S α p.projection (cost C*Q*W) := by
  have r : 0<shellRadius a j := by unfold shellRadius; positivity
  apply (p.bound (by positivity) (by positivity)).mono
  exact le_of_eq (by unfold cost; field_simp)

abbrev Adjoint (S : Set P) (α C X : ℝ) (e : DyadicError) (n j : ℕ) :=
  Interaction (e.positive n) S α j (C*(e.a n)^2*e.d n j) (C*(X*ratio e.σ^j))

theorem adjoint_bound (p : Adjoint S α C X e n j) (hC : 0≤C) (hX : 0≤X) :
    BoxBound S α p.projection (cost C*X*e.weight n j) := by
  have d := (e.annular n j).1
  have t := ratio_pos e.σ
  apply (p.bound (by positivity) (by positivity)).mono
  rw [DyadicError.weight,defect_rescaling (e.positive n)]
  exact le_of_eq (by unfold shellRadius cost; ring)

abbrev Edge (S : Set P) (α C X : ℝ) (e : DyadicError) (n j : ℕ) :=
  Weighted (e.positive n) S α j C ((e.cutoff n)^2) (X*(e.cutoff n)^e.σ)

theorem edge_bound (p : Edge S α C X e n j) (hC : 0≤C) (hX : 0≤X) :
    BoxBound S α p.projection (cost C*X*e.edge n) := by
  have w := e.cutoff_nn n
  apply (weighted_bound p hC (sq_nonneg _) (by positivity)).mono
  have u : e.edge n=(e.cutoff n)^e.σ*(e.cutoff n)^2 := by
    rw [DyadicError.edge,Real.rpow_add_of_nonneg w e.exponent.le (by norm_num),
      Real.rpow_two]
  rw [u]
  exact le_of_eq (by ring)

theorem add_motion {X Y : ℝ} (hC : 0≤C) (hX : 0≤X) (hY : 0≤Y) (hY' : Y≤1)
    (u : Weighted ha S α j C (Y^2) (X*W))
    (v : Weighted ha S α j C (2*Y) (X*W)) (hw : 0≤W) :
    BoxBound S α (fun x => u.projection x+v.projection x) (3*cost C*(Y*X)*W) := by
  apply ((weighted_bound u hC (by positivity) (by positivity)).add
    (weighted_bound v hC (by positivity) (by positivity))).mono
  have g := mul_le_of_le_one_right hY hY'
  have h := mul_le_mul_of_nonneg_left g (cost_nn C)
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hX hw)]

end ShellTests

end Ricci5.EguchiHanson.Link
