import Ricci5.KummerB2Power
import Ricci5.KummerB2Marking
import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative

/-! # The scaled centre density and its actual logarithmic derivative -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

theorem Full.det {G : Ω → Param m → ι → Mx}
    (h : ∀ i j, Full U (fun w p t => G w p t i j)) :
    Full U (fun w p t => (G w p t).det) := by
  simp_rw [Matrix.det_apply']
  exact Full.sum (fun σ => Full.scale (Full.prod (fun i => h (σ i) i)) _)

namespace Marking
variable {M : Marking A Ω m}

def density (M : Marking A Ω m) : Quantity Ω m ι :=
  fun w p i => Real.sqrt (M.G w p i 0).det

def detQ (M : Marking A Ω m) : Quantity Ω m ι :=
  fun w p i => (M.G w p i 0).det

theorem positive (M : Marking A Ω m) (w p i x) (hx : x ∈ ball (0:X) A.R) :
    (M.G w p i x).PosDef := A.metric.positive (M.idx w p,i) x hx

theorem det_pos (M : Marking A Ω m) (w p i) : 0 < M.detQ w p i :=
  (M.positive w p i _ (mem_ball_self A.pos)).det_pos

theorem density_pos (M : Marking A Ω m) (w p i) : 0 < M.density w p i :=
  Real.sqrt_pos.mpr (M.det_pos _ _ _)

theorem SmoothMetric.det (h : M.SmoothMetric U) : Full U M.detQ :=
  Full.det (G:=fun w p i => M.G w p i 0) (fun i j => (h.1 i j).center A.pos)

theorem SmoothMetric.lower_det (h : M.SmoothMetric U) : Lower U M.detQ := by
  apply Lower.of_inv (fun w p _ i => M.det_pos w p i)
  have e := Full.det (U:=U) (G:=fun w p i => (M.G w p i 0)⁻¹)
    (fun i j => (h.2 i j).center A.pos)
  simp only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at e
  exact e.val

theorem SmoothMetric.density (h : M.SmoothMetric U) : Full U M.density := by
  unfold Marking.density
  simp_rw [Real.sqrt_eq_rpow]
  exact h.det.rpow h.lower_det _

theorem SmoothMetric.lower_density (h : M.SmoothMetric U) : Lower U M.density := by
  unfold Marking.density
  simp_rw [Real.sqrt_eq_rpow]
  exact h.lower_det.rpow h.det _

def delta (M : Marking A Ω m) (l : Fin m) (w : Ω) (p : Param m) (i : ι) :=
  ShiftedSlice.variation (fun q => M.G w q i) l p

theorem partial_line {f : Param m → ℝ} {p : Param m} (d : DifferentiableAt ℝ f p)
    (l : Fin m) :
    HasDerivAt (fun t : ℝ => f (p+t • Pi.single l 1)) (D f l p) 0 :=
  d.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((((hasDerivAt_id (0:ℝ)).smul_const (Pi.single l 1 : Param m)).const_add p).congr_deriv
      (one_smul ℝ _)) (by simp)

theorem SmoothMetric.d_density (h : M.SmoothMetric U) (w p) (hp : p ∈ U.dom w) (i l) :
    qd M.density l w p i =
      (1/2) * trace ((M.G w p i 0)⁻¹ * M.delta l w p i 0) * M.density w p i := by
  let H := fun t : ℝ => M.G w (p+t • Pi.single l 1) i 0
  have h₀ : H 0 = M.G w p i 0 := by simp [H]
  have d := DifferentialGeometry.Integral.Measure.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    H (M.delta l w p i 0) 0 (fun j k => partial_line
      ((((h.1 j k).center A.pos).smooth _ _ hp i).differentiableAt (by simp)) l)
    (by rw [h₀]; exact M.det_pos w p i)
  rw [h₀] at d
  exact (partial_line ((h.density.smooth _ _ hp i).differentiableAt (by simp)) l).unique d

end Marking
end Ricci5.Kummer.AxialGauge
