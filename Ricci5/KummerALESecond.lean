import Ricci5.KummerALEFirst

/-! # Material derivative of an evolving trace-free mode -/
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

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

def SpinRate (A : ℝ → Spin) (v : Spin) (t : ℝ) :=
  ∀ i, HasDerivAt (fun q => A q i) (v i) t

theorem SpinRate.tensor (k : SpinRate A v t) :
    Rate (fun y => ALE.tensor (A y)) (ALE.tensor v) t := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ALE.tensor] <;>
    first | exact k _ | exact (k _).neg | exact hasDerivAt_const _ _

theorem amp_diff (p : 0 < b) (w : ℝ) : DifferentiableAt ℝ (amp b) w := by
  have e : amp b = fun y => b/(y^2+b^2) := funext fun y => by rw [amp,rad_four]
  rw [e]
  fun_prop (disch := positivity)

theorem mode_diff (h : 0 < b) (v : Spin) (x : Space4) : DMat (mode b v) x := by
  intro i j
  exact ((amp_diff h (x 0)).comp x (hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 4) x).differentiableAt).mul_const _

theorem mode_fixed (h : 0 < b) (u v : Spin) (x : Space4) :
    along (mode b v) (beta b u) x = 0 := by
  ext i j
  simp only [along,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,gradient,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : k = 0
  · rw [e,beta_zero,zero_mul]
  have a := ((amp_diff h (x 0)).hasFDerivAt.comp x (hasFDerivAt_apply (𝕜:=ℝ)
    (0:Fin 4) x)).mul_const (tensor v i j)
  unfold partialDeriv
  rw [show fderiv ℝ (fun y => mode b v y i j) x = _ from a.fderiv]
  simp [Ne.symm e]

def modeRate (b d : ℝ) (v w : Spin) (x : Space4) :=
  tailRate b (rad b (x 0)) d • tensor v + amp b (x 0) • tensor w

theorem mode_rate (k : HasDerivAt B d t) (l : SpinRate A v t) (h : 0 < B t) (x : Space4) :
    Rate (fun y => mode (B y) (A y) x) (modeRate (B t) d (A t) v x) t :=
  fun i j => (amp_rate k h _).fun_mul (l.tensor i j)

theorem TT_rate (k : HasDerivAt B d t) (l : SpinRate A v t) (h : 0 < B t)
    (p : x ∈ chart 0) (u : Spin) :
    Rate (fun y => TT (B y) (A y) x)
      (inBasis (E (B t) x) (modeRate (B t) d (A t) v x +
        material (drift (B t) (amp (B t) (x 0)) d u) (mode (B t) (A t) x)) +
        lie (TT (B t) (A t)) (beta (B t) u) x) t := by
  apply moving_basis (E_diff h x) (mode_diff h (A t) x) (frame_rate k h p u) _ rfl rfl
  rw [mode_fixed h,add_zero]
  exact mode_rate k l h x

end Ricci5.ALE
