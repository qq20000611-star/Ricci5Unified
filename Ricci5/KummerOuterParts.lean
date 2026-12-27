import Ricci5.KummerOuterMiss

/-! # Integration by parts past a puncture by deleting null families of parallel lines -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

theorem support_window (h : Band H) {x : Y} (a : x ∈ tsupport H) : x.1 ∈ window := by
  have b : tsupport H ⊆ Prod.fst ⁻¹' window :=
    closure_minimal (fun y e => Classical.byContradiction fun k => e (h.supported y k)) (isClosed_Icc.preimage continuous_fst)
  exact b a

theorem parts (h : Band H)
    (a : Integrable (fun y => pd i H y * F y))
    (b : Integrable (fun y => H y * G y))
    (c : Integrable (fun y => H y * F y))
    (d : ∀ y : Y, y.1 ∈ window → 0 < radius v y → HasLineDerivAt ℝ F (G y) y (dir i)) :
    (∫ y, pd i H y * F y) = -∫ y, H y * G y := by
  obtain ⟨j,e⟩ := spare i
  have l := keep_ae v j F
  have r := keep_ae v j G
  have m (p : Field) : (fun y => p y * F y) =ᵐ[volume] fun y => p y * keepF v j F y :=
    l.mono fun y t => congrArg (p y * ·) t.symm
  have n : (fun y => H y * G y) =ᵐ[volume] fun y => H y * keepF v j G y :=
    r.mono fun y t => congrArg (H y * ·) t.symm
  rw [integral_congr_ae (m _),integral_congr_ae n,← add_eq_zero_iff_eq_neg,add_comm,add_eq_zero_iff_eq_neg]
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℝ) (v:=dir i) (g:=keepF v j F) (g':=keepF v j G)
    (f:=H) (f':=pd i H) (a.congr (m _)) (b.congr n) (c.congr (m _))
    (fun y _ => (h.smooth.differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _)
    (fun y m => keep_deriv e (d y (support_window h m)))

end Ricci5.Outer
