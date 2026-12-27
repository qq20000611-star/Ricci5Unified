import Ricci5.KummerB2Correction

/-! # Raising the solution in physical and rescaled coordinates -/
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
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}
namespace Correction
variable (B : M.Correction U)

/-- Coordinates of the actual vector, i.e. its physical-size components
divided by the scale. The scalar volume normalization cancels. -/
def vector (w : Ω) (i : ι) : GaugeFamily 4 m :=
  fun l p x => (M.G w p i x)⁻¹ *ᵥ (M.s w i)⁻¹ • M.read w i (B.b l w p) x

def Bounds (a : Ω → ℝ) (ν : ℝ) :=
  ∀ l j, Rated U A.R (speed a M.s ν) (fun w p i x => M.read w i (B.b l w p) x j)

theorem lower (c : Ω → Param m → ℝ) (w p) (i l x)
    (hx : x ∈ ball (0:X) A.R) :
    lowerField (M.fibre c w i p) (B.vector w i l p) x =
      c w p • M.s w i • M.read w i (B.b l w p) x := by
  have t := M.radius w i
  rw [lowerField,fibre,H,vector,smul_mulVec,smul_mulVec,mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (M.positive w p i x hx).det_pos.ne'.isUnit,one_mulVec,
    smul_smul,smul_smul,smul_smul]
  congr 1
  field_simp

variable {B}
theorem Bounds.component (d : B.Bounds a ν) (r : Radii a M.s) (l j) :
    Rated U A.R (target a M.s ν)
      (fun w p i x => (M.s w i)⁻¹ * M.read w i (B.b l w p) x j) := by
  refine Mixed.congr (d l j) ?_
  rintro ⟨t,i⟩ x _
  simp only [sample,r.speed_eq,← div_eq_inv_mul]
  ring

theorem Bounds.vector (d : B.Bounds a ν) (h : M.SmoothMetric U) (r : Radii a M.s) (l j) :
    Rated U A.R (target a M.s ν) (fun w p i x => B.vector w i l p x j) :=
  Rated.sum fun k => (d.component r l k).mul_left (h.2 j k)

theorem Bounds.physical (d : B.Bounds a ν) (h : M.SmoothMetric U) (r : Radii a M.s) (l j) :
    Rated U A.R (speed a M.s ν) (fun w p i x => M.s w i*B.vector w i l p x j) := by
  refine Mixed.congr (d.vector h r l j) ?_
  rintro ⟨t,i⟩ x _
  simp only [sample,r.speed_eq]
  rw [mul_div_mul_left _ _ (r.spos t.w i).ne']

theorem Bounds.mixed (d : B.Bounds a ν) (h : M.SmoothMetric U) (r : Radii a M.s)
    (v : 0 < ν) (l j) : Mixed U A.R (fun w p i x => B.vector w i l p x j) :=
  (d.vector h r l j).mixed (r.pow_pos _) (r.bounded (by positivity))

end Correction
end Marking
end Ricci5.Kummer.AxialGauge
