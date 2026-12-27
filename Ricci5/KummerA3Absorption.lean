import Ricci5.KummerA3Boxes
import Ricci5.KummerA3Compact

/-! # Absorbing the multiplier and applying the compact perturbation theorem -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : Problem X Y Z} {K α C D ε : ℝ}

def loss (C K D : ℝ) := C + (C*K+1)*D

theorem loss_pos (hC : 0 < C) (hK : 0 ≤ K) (hD : 0 ≤ D) : 0 < loss C K D := by
  unfold loss
  positivity

theorem Problem.absorb (hC : 0 < C) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (small : loss C K D * ε ≤ 1/2)
    (coer : ∀ w, p.Projected w → ‖w‖ ≤ C * ‖p.P w‖)
    (modes : ‖p.M‖ ≤ K)
    {f : Y} {w : X} {v : Z} (sol : p.Solution f w v)
    (mult : ‖v‖ ≤ D * (‖f‖ + ε*‖w‖)) :
    ‖w‖ + ‖v‖ ≤ 2 * loss C K D * ‖f‖ := by
  have a : ‖w‖ ≤ C * (‖f‖ + K*‖v‖) := by
    refine (coer _ sol.2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [sol.1]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (p.M.le_of_opNorm_le modes v))
  have b := mul_le_mul_of_nonneg_left mult (show 0 ≤ C*K+1 by positivity)
  have z := mul_le_mul_of_nonneg_right small (norm_nonneg w)
  unfold loss at *
  linarith only [a,b,z,mul_nonneg (mul_nonneg hC.le he) (norm_nonneg w),norm_nonneg v]

/-- One can verify this in a finite union of compact coordinate
    patches on each individual strip. No common bound is required. -/
inductive Lower (p : Problem X Y Z) (α : ℝ) : Prop
  | samples {D : Type} [PseudoMetricSpace D] [CompactSpace D] (j : FirstOrder p.N α D)

theorem Lower.compact [CompleteSpace Z] (l : Lower p α) (hal : α ∈ Ioo (0:ℝ) 1) :
    IsCompactOperator p.N := by
  cases l with
  | samples j => exact j.compact hal.1 hal.2

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded solution operators, uniqueness among all admissible sections,
    and both estimates. The equation here is the original one with
    vanishing integral moments, not its differentiated version. -/
def Inverse (m : Material p ι H) (C D ε : ℝ) :=
  ∃ (W : Y →L[ℝ] X) (R : Y →L[ℝ] Z), ∀ f,
    m.solves f (W f) (R f) ∧
    (∀ w v, m.solves f w v → w = W f ∧ v = R f) ∧
    ‖W f‖ + ‖R f‖ ≤ C * ‖f‖ ∧
    ‖R f‖ ≤ D * ‖f‖ + D * ε * ‖W f‖ ∧
    R f = -p.G.symm (p.C f + p.N (W f))

theorem inverse_of_estimate [CompleteSpace X] (m : Material p ι H)
    (compact : IsCompactOperator p.N)
    (est : ∀ f w v, p.Solution f w v → ‖w‖ + ‖v‖ ≤ C * ‖f‖)
    (mult : ∀ f w v, p.Solution f w v → ‖v‖ ≤ D * (‖f‖ + ε*‖w‖)) :
    Inverse m C D ε := by
  have trivial (w v) (h : p.Solution 0 w v) : w = 0 := by
    have e := est _ _ _ h
    rw [norm_zero,mul_zero] at e
    exact norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg v)).trans e)
  obtain ⟨W,R,h⟩ := p.solve compact trivial
  refine ⟨W,R,fun f => ?_⟩
  obtain ⟨e,uniq⟩ := h f
  have s := (m.equivalence _ _ _).mpr e
  exact ⟨s,fun w v q => uniq w v ((m.equivalence _ _ _).mp q),est _ _ _ e,
    (mult _ _ _ e).trans_eq (by ring),m.formula s⟩
end Ricci5.Kummer.MovingCap
