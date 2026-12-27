import Ricci5.KummerALESecond
import Ricci5.KummerALEIdentity

/-! # The actual horizontal operator of the exact moving cap -/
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

def changeRate (H : ℝ → Space4 → Mat4) (V : Space4 → Space4) (t : ℝ) (x : Space4) : Mat4 :=
  Matrix.of (fun i j => deriv (fun s => H s x i j) t) - lie (H t) V x

theorem change_eq {H : ℝ → Space4 → Mat4}
    (q : Rate (fun y => H y x) (C + lie (H t) V x) t) :
    changeRate H V t x = C := by
  unfold changeRate
  ext i j
  simp only [Matrix.of_apply,Matrix.sub_apply,(q i j).deriv,Matrix.add_apply,add_sub_cancel_right]

def strain (B : ℝ → ℝ) (U : ℝ → Spin) (t : ℝ) :=
  changeRate (fun y => sym (B y)) (beta (B t) (U t)) t

theorem strain_eq (k : HasDerivAt B d t) (h : 0 < B t) (p : x ∈ chart 0) (U : ℝ → Spin) :
    strain B U t x = TT (B t) (velocity (B t) d (U t)) x :=
  change_eq (H:=fun y => sym (B y)) (metric_rate k h p _)

def axial (B : ℝ → ℝ) (U : ℝ → Spin) (t : ℝ) (x : Space4) : Mat4 :=
  changeRate (strain B U) (beta (B t) (U t)) t x -
  strain B U t x * (sym (B t) x)⁻¹ * strain B U t x

theorem change_congr {H W : ℝ → Space4 → Mat4}
    (q : ∀ᶠ y in 𝓝 t, H y x = W y x) (z : H t =ᶠ[𝓝 x] W t) :
    changeRate H V t x = changeRate W V t x := by
  have l (i j : Fin 4) : (fun y => H y x i j) =ᶠ[𝓝 t] fun y => W y x i j :=
    q.mono fun _ e => congrArg (fun M : Mat4 => M i j) e
  have k (i j : Fin 4) : (fun y => H t y i j) =ᶠ[𝓝 x] fun y => W t y i j :=
    z.mono fun _ e => congrArg (fun M : Mat4 => M i j) e
  ext i j
  rw [changeRate,changeRate,Matrix.sub_apply,Matrix.sub_apply]
  simp only [lie,lieMetric,Matrix.of_apply,(l i j).deriv_eq,
    partial_germ_eq (k _ _),q.self_of_nhds]

theorem change_mode (k : HasDerivAt B d t) (l : SpinRate A v t) (h : 0 < B t)
    (p : x ∈ chart 0) (u : Spin) :
    changeRate (fun y => TT (B y) (A y)) (beta (B t) u) t x =
      inBasis (E (B t) x) (modeRate (B t) d (A t) v x +
        material (drift (B t) (amp (B t) (x 0)) d u) (mode (B t) (A t) x)) :=
  change_eq (H:=fun y => TT (B y) (A y)) (TT_rate k l h p _)

end Ricci5.ALE
