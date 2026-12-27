import Ricci5.KummerB4Average

/-! # The common mixed term uses only the continuous time derivative of the original path -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]


structure Path (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  p : ℝ → ℝ → P
  pq : ℝ → ℝ → P
  pqq : ℝ → ℝ → P
  pt : ℝ → ℝ → P
  first : ∀ t x, HasDerivAt (p t) (pq t x) x
  second : ∀ t x, HasDerivAt (pq t) (pqq t x) x
  time : ∀ t x, HasDerivAt (fun l => p l x) (pt t x) t
  c_q : Continuous (Function.uncurry pq)
  c_qq : Continuous (Function.uncurry pqq)
  c_t : Continuous (Function.uncurry pt)

namespace Path
variable (p : Path P) (h t x : ℝ)

def u := avg (p.pq t) h x
def v := avg (p.pqq t) h x
def z := avg (p.pt t) h x
def m := secant (p.pt t) h x
def w := secant (p.pqq t) h x

variable {h} (e : h ≠ 0)
include e

theorem uq : HasDerivAt (p.u h t) (p.v h t x) x := by
  have k := average_deriv e (f:=p.pq t)
    (p.c_q.comp (continuous_const.prodMk continuous_id)) x
  rw [v,average_eq e (p.second t) (p.c_qq.comp (continuous_const.prodMk continuous_id))]
  exact k

theorem vq : HasDerivAt (p.v h t) (p.w h t x) x :=
  average_deriv e (p.c_qq.comp (continuous_const.prodMk continuous_id)) x

theorem zq : HasDerivAt (p.z h t) (p.m h t x) x :=
  average_deriv e (p.c_t.comp (continuous_const.prodMk continuous_id)) x

theorem ut : HasDerivAt (fun l => p.u h l x) (p.m h t x) t := by
  have k := ((p.time t (x+h)).sub (p.time t x)).const_smul (h⁻¹)
  refine k.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)
  exact average_eq e (p.first l) (p.c_q.comp (continuous_const.prodMk continuous_id)) x
end Path
end Weak

end Ricci5.Kummer.Residual
