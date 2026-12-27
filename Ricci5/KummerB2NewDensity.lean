import Ricci5.KummerB2Bianchi

/-! # First variation of the normalized volume in physical coordinates -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open MeasureTheory
variable {Y : Type*} [MeasurableSpace Y] {ρ : Radii a M.s}
namespace Volumes
variable (P : M.Volumes U ρ Y)

def J (c : Ω → Param m → ℝ) : Quantity Ω m Y :=
  fun w p y => Real.sqrt (M.H c w p (P.site w y) 0).det

theorem J_eq (c : Ω → Param m → ℝ) (w p y) :
    P.J c w p y = c w p ^ 2 * M.jac P.site w p y := by
  rw [J,H,Matrix.det_smul,Fintype.card_fin,show c w p ^ 4 = (c w p ^ 2)^2 by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  rfl

theorem measured_J (c : Ω → Param m → ℝ) : Measured U P.μ (P.J c) := by
  intro w p hp
  simp only [show P.J c w p = fun y => c w p^2 * M.jac P.site w p y from
    funext (P.J_eq _ _ _)]
  exact (P.data _ _ hp).const_mul _

theorem full_J (h : M.SmoothMetric U) (b : Scalar U a c) : Full U (P.J c) := by
  have e : Full U (fun w p (_ : Y) => c w p) := b.full.reindex fun _ _ => ()
  exact ((e.mul e).mul (P.jac_full h)).congr fun w p _ y =>
    by rw [P.J_eq,sq]

theorem integral_J (h : M.SmoothMetric U) (b : Scalar U a c) (w p)
    (hp : p ∈ U.dom w) : Integrable (P.J c w p) (P.μ w) := by
  let _ := P.finite
  exact (P.measured_J c).integrable (P.full_J h b) w p hp

theorem trace_eq (b : Scalar U a c) (w p) (hp : p ∈ U.dom w) (i l) :
    fibreTrace (M.fibre c w i p) (ShiftedSlice.variation (M.fibre c w i) l p) 0 =
      trace ((M.H c w p i 0)⁻¹ * M.changeH c l w p i 0) := by
  have a := sq_pos_of_pos (M.radius w i)
  have e : ShiftedSlice.variation (M.fibre c w i) l p 0 =
      M.s w i ^ 2 • M.changeH c l w p i 0 := by
    ext j k
    exact M.variation_scale _ _ _ _ _ _ _ _
  rw [fibreTrace,e,fibre,inv_rescale a (b.hpos _ _ hp _ _ (mem_ball_self A.pos)),
    Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ a.ne']

theorem first_variation (h : M.SmoothMetric U) (b : Scalar U a c)
    (w p) (hp : p ∈ U.dom w) (l y) :
    qd (P.J c) l w p y = (1/2) *
      fibreTrace (M.fibre c w (P.site w y) p)
        (ShiftedSlice.variation (M.fibre c w (P.site w y)) l p) 0 * P.J c w p y := by
  let i := P.site w y
  let G := fun t : ℝ => M.H c w (p+t • Pi.single l 1) i 0
  have h₀ : G 0 = M.H c w p i 0 := by simp [G]
  have d := DifferentialGeometry.Integral.Measure.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    G (M.changeH c l w p i 0) 0 (fun j k => partial_line
      ((((b.entries h j k).center A.pos).smooth _ _ hp i).differentiableAt (by simp)) l)
    (by rw [h₀]; exact (b.hpos _ _ hp _ _ (mem_ball_self A.pos)).det_pos)
  rw [h₀] at d
  rw [trace_eq b w p hp]
  exact (partial_line (((P.full_J h b).smooth _ _ hp y).differentiableAt (by simp)) l).unique d

end Volumes
end Marking
end Ricci5.Kummer.AxialGauge
