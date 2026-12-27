import Ricci5.KummerExactCutDensity

/-! # Lossless thermal phase reading on a finite-radius cap -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.ExactCut

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin signedMass density)
variable {dz dt V₀ : ℝ} {uz ut dv v₀ : Spin}

open ALE (inBasis rad E)

theorem full_density {Q : Space4 → Mat4} (ha : 0 < a) (q : a ≤ R/2)
    (e : ∀ x ∈ chart 0, Q x = inBasis (E (a^2) x)
      (ALE.residual a dz dt V₀ uz ut dv (rad (a^2) (x 0)))) (w₀ : Spin) :
    ALE.moment a w₀ (localizeMat (a^2) (mask R) Q) = ALE.moment a w₀ Q := by
  have h : ∀ x ∈ chart 0, localizeMat (a^2) (mask R) Q x = inBasis (E (a^2) x)
      (mask R (rad (a^2) (x 0)) • ALE.residual a dz dt V₀ uz ut dv (rad (a^2) (x 0))) := by
    intro x m
    rw [localizeMat,e _ m,ALE.inBasis_smul]
  rw [ALE.moment_eq (M:=fun r => mask R r • ALE.residual a dz dt V₀ uz ut dv r) ha h,
    ALE.moment_eq ha e]
  refine Eq.trans ?_ (preserve_density ha q)
  apply integral_congr_ae
  filter_upwards with r
  simp only [ALE.density,ALE.shell,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  simp only [mul_left_comm _ (mask R r),← Finset.mul_sum,mul_assoc]

variable {A T : ℝ → Spin} {z : ℝ}

theorem thermal (h : ∀ y, ALE.regular (A y)) (d : ContDiff ℝ 2 A)
    (k : DifferentiableAt ℝ T t) (e : T t = A z) (V : ℝ)
    (q : ALE.radius (A z) ≤ R/2) :
    CapTest.read (A z) (mask R) (ALE.coreForce A T z t V) =
      deriv T t - deriv (deriv A) z - V • deriv A z := by
  let a := ALE.radius (A z)
  have p : 0 < a := Real.sqrt_pos.mpr (h z).positive
  have l : ALE.area A z = a^2 := (Real.sq_sqrt (h z).positive.le).symm
  have j : ALE.area T t = ALE.area A z := congrArg Kummer.PeriodFrame.magnitude e
  rw [← ALE.thermal h d k e V]
  unfold CapTest.read ALE.project
  congr 1
  funext i
  apply congrArg (fun r => r/Real.pi^2)
  refine full_density (dz:=deriv (ALE.area A) z) (dt:=deriv (ALE.area T) t)
    (V₀:=V) (uz:=ALE.spin A z) (ut:=ALE.spin T t) (dv:=deriv (ALE.tangent A) z) p q ?_ _
  intro x m
  rw [ALE.coreForce,ALE.horizontal_eq (Eventually.of_forall (fun y =>
    ALE.area_rate (h y) (d.differentiable (by norm_num) y))) (ALE.tangent_rate h d z)
    (ALE.area_rate (e.symm ▸ h z) k) j (h z).positive m V,l]
  rfl

end Ricci5.ExactCut
