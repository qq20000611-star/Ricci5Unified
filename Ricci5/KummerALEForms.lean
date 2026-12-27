import Ricci5.KummerALECartan

/-! # The coframe in coordinates fixed under a change of area -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

def weight (b w : ℝ) (j : Fin 4) :=
  ![1/(2*rad b w),rad b w/2,rad b w/2,w/(2*rad b w)] j

def forms (x : Space4) (j : Fin 4) : Space4 :=
  Fin.cases (dx 0) (link x) j

def E (b : ℝ) (x : Space4) : Mat4 := fun k => weight b (x 0) k • forms x k

def sym (b : ℝ) (x : Space4) := (E b x)ᵀ * E b x

theorem E_entry (b : ℝ) (x : Space4) (k i : Fin 4) :
    E b x k i = weight b (x 0) k * forms x k i := rfl

theorem forms_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun y => forms y i j) := by
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i => exact link_smooth i j

theorem weight_smooth (h : 0 < b) (k : Fin 4) :
    ContDiff ℝ ∞ (fun w => weight b w k) := by
  fin_cases k <;> simp [weight,rad] <;> fun_prop (disch := intros; positivity)

theorem E_smooth (h : 0 < b) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun y => E b y i j) :=
  ((weight_smooth h i).comp (contDiff_apply ℝ ℝ (0:Fin 4))).mul (forms_smooth i j)

def sign (k : Fin 4) : ℝ := ![-1,1,1,-1] k

theorem weight_rate {B : ℝ → ℝ} (k : HasDerivAt B d t) (p : 0 < B t) (w : ℝ) (i : Fin 4) :
    HasDerivAt (fun y => weight (B y) w i)
      (sign i * (amp (B t) w * d/2) * weight (B t) w i) t := by
  have g := rad_rate k p w
  have e := rad_pos p w
  have f (m : ℝ) := (hasDerivAt_const (𝕜:=ℝ) t m).div (g.const_mul 2) (by positivity)
  fin_cases i <;> simp only [sign,weight] <;> first
    | exact (f 1).congr_deriv (by simp; field_simp)
    | exact (f w).congr_deriv (by simp; field_simp)
    | exact (g.div_const 2).congr_deriv (by simp; ring)

theorem E_rate {B : ℝ → ℝ} (k : HasDerivAt B d t) (p : 0 < B t) (x : Space4) (i j : Fin 4) :
    HasDerivAt (fun y => E (B y) x i j)
      (sign i * (amp (B t) (x 0) * d/2) * E (B t) x i j) t := by
  simpa only [E_entry,mul_assoc] using (weight_rate k p (x 0) i).mul_const (forms x i j)

end Ricci5.ALE
