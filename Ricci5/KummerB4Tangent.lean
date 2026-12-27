import Ricci5.KummerB4Homogeneous
import Ricci5.KummerB4Derivatives

/-! # One spatial derivative of a homogeneous operation at full Hölder regularity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}
variable [FiniteDimensional ℝ F]

def tangent (P : E → F → G) (x : E × E) (y : F × F) :=
  fderiv ℝ (Function.uncurry P) (x.1,y.1) (x.2,y.2)

namespace Homogeneous
variable {n : ℕ} {P : E → F → G} (p : Homogeneous n P)
include p
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tangent_smooth :
    ContDiff ℝ 1 (fun z : (E × E) × (F × F) => tangent P z.1 z.2) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry P)) :=
    p.smooth.fderiv_right (by norm_num)
  unfold tangent
  exact (h.comp (show ContDiff ℝ 1 (fun z : (E × E) × (F × F) => (z.1.1,z.2.1))
    from by fun_prop)).clm_apply (by fun_prop)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tangent_scale (x : E × E) (y : F × F) (s : ℝ) :
    tangent P x (s • y) = s^n • tangent P x y := by
  have d (b : F × F) :
      HasDerivAt (fun r => P (ray x.1 x.2 r) (ray b.1 b.2 r)) (tangent P x b) 0 := by
    exact line (p.smooth.differentiable (by norm_num) (x.1,b.1)) (x.2,b.2)
  apply (d _).unique
  apply ((d y).const_smul (s^n)).congr_of_eventuallyEq
  filter_upwards with t
  have j : ray (s • y).1 (s • y).2 t = s • ray y.1 y.2 t := by
    simp only [ray,Prod.smul_fst,Prod.smul_snd,smul_add,smul_comm s t]
  rw [j,p.scale]
  rfl

theorem tangent_bound {x : Points I → E × E} {y : Points I → F × F}
    (a : H d 1 x) (b : H d w y) : H d (w^n) (fun i => tangent P (x i) (y i)) := by
  have e := ((a.pair b.normalize).smooth p.tangent_smooth).scale
    (u:=w^n) (fun i => pow_nonneg (b.nonneg i) n)
  rw [mul_one] at e
  refine e.congr fun i => ?_
  simp only [scaleBy,Pi.pow_apply,←p.tangent_scale,b.recover]

end Homogeneous

end Ricci5.Kummer.Residual
