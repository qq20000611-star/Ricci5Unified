import Ricci5.KummerFoliationCore

/-! # Unconditional thermal projection formula for the B4 reference term -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

variable {A T : ℝ → Spin} {s : ℝ}

open MeasureTheory EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open EguchiHanson.PeriodForm
open Kummer.PeriodFrame (magnitude)
variable {v : Spin} {P₀ P₁ : Space4 → Mat4}

theorem project_congr (h : ALE.regular v) (e : EqOn P₀ P₁ ALE.box) :
    ALE.project v P₀ = ALE.project v P₁ := by
  have u := Real.sqrt_pos.mpr h.positive
  unfold ALE.project
  congr 1
  funext i
  apply congrArg (fun t => t / Real.pi^2)
  apply integral_congr_ae
  filter_upwards [ae_box u] with y a
  simp only [ALE.test,e (ALE.box_mem u a)]

theorem heat_projection (l : ∀ y, ALE.regular (A y)) (d : ContDiff ℝ 2 A)
    (k : DifferentiableAt ℝ T t) (h : T t = A s)
    (f : Frame Space4 I) (Z : Space4 → Space4) :
    ALE.project (A s) (integrand f A T s t Z) = deriv T t - deriv (deriv A) s := by
  have g : EqOn (integrand f A T s t Z) (ALE.coreForce A T s t 0) ALE.box :=
    fun _ e => integrand_eq l d k h f Z e.1
  rw [project_congr (l s) g,ALE.thermal l d k h,zero_smul,sub_zero]

theorem projected_zero_iff (l : ∀ y, ALE.regular (A y)) (d : ContDiff ℝ 2 A)
    (k : DifferentiableAt ℝ T t) (h : T t = A s)
    (f : Frame Space4 I) (Z : Space4 → Space4) :
    ALE.project (A s) (integrand f A T s t Z) = 0 ↔ deriv T t = deriv (deriv A) s := by
  rw [heat_projection l d k h,sub_eq_zero]

end Ricci5.Foliation
