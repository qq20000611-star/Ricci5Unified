import Ricci5.KummerFoliationFirstOrder

/-! # The reference residual is the exact Euler integrand in the three-period heat equation -/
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

variable (l : ∀ y, ALE.regular (A y)) (d : ContDiff ℝ 2 A)
include l d

theorem good (s : ℝ) (e : x ∈ chart 0) :
    Good (ALE.area A) (spinLine A s) (s,x) :=
  ⟨(l s).positive,(area_smooth l d).contDiffAt,
    (spinLine_smooth A s).contDiffAt.of_le (by simp),e⟩

theorem axial_line (s : ℝ) (p : x ∈ chart 0) :
    ALE.axial (ALE.area A) (spinLine A s) s x =
      ALE.axial (ALE.area A) (ALE.spin A) s x := by
  have m := Eventually.of_forall (f:=𝓝 s) fun y => ALE.area_rate (l y) (d.differentiable (by norm_num) y)
  have h : 0 < ALE.area A s := (l s).positive
  rw [ALE.axial_eq m (line_tangent l d s) h p,
    ALE.axial_eq m (U:=ALE.spin A) (ALE.tangent_rate l d s) h p,spinLine_center]

def integrand (f : Frame Space4 I) (A T : ℝ → Spin) (s t : ℝ) (Z : Space4 → Space4) :=
  force f (ALE.area A) (spinLine A s) s (deriv (ALE.area T) t) (ALE.spin T t) Z

theorem integrand_eq (k : DifferentiableAt ℝ T t) (h : T t = A s)
    (f : Frame Space4 I) (Z : Space4 → Space4) (e : x ∈ chart 0) :
    integrand f A T s t Z x = ALE.coreForce A T s t 0 x := by
  have tc := ALE.area_rate (h.symm ▸ l s : ALE.regular (T t)) k
  have g : ALE.area T t = ALE.area A s := congrArg Kummer.PeriodFrame.magnitude h
  have u : 0 < ALE.area T t := g.symm ▸ (show 0 < ALE.area A s from (l s).positive)
  have r := (good l d s e).force_eq f (deriv (ALE.area T) t) (ALE.spin T t) Z
  dsimp only at r
  rw [integrand,r,axial_line l d s e,ALE.coreForce,ALE.horizontalTerm,ALE.strain_eq tc u e,
    g,zero_smul,sub_zero]

end Ricci5.Foliation
