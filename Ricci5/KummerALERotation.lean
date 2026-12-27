import Ricci5.KummerALEBody

/-! # Differentiating the lifted period in an orientation-reversing frame -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer.PeriodFrame
open scoped Quaternion
variable {q p : ℍ} {Q : ℝ → ℍ} {A : ℝ → Spin} {U : ℝ → Spin} {B f : ℝ → ℝ}

theorem unit_right (h : Quaternion.normSq q = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star,h]; simp
theorem unit_left (h : Quaternion.normSq q = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self,h]; simp

theorem star_deriv (h : HasDerivAt Q p t) :
    HasDerivAt (fun s => star (Q s)) (star p) t :=
  conjugate.hasFDerivAt.comp_hasDerivAt t h

theorem lie_algebra (h : HasDerivAt Q p t) (k : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1) :
    star p * Q t = -(star (Q t) * p) := by
  have g := (star_deriv h).fun_mul h
  have e : (fun y => star (Q y) * Q y) =ᶠ[𝓝 t] fun _ => (1:ℍ) := k.mono fun _ m => unit_left m
  exact eq_neg_of_add_eq_zero_left (g.unique
    ((hasDerivAt_const (𝕜:=ℝ) t (1:ℍ)).congr_of_eventuallyEq e))

theorem derivative_algebra (k : Quaternion.normSq q = 1) (l : star p * q = -(star q * p))
    (u v : Spin) :
    (p * body u + q * body v) * star q + q * body u * star p =
      q * body (v - crossProduct3 ((2:ℝ) • axes (star q*p)) u) * star q := by
  have a : q * (star q * p) = p := by rw [←mul_assoc,unit_right k,one_mul]
  have e : -(star q*p)*star q = star p := by rw [←l,mul_assoc,unit_right k,mul_one]
  rw [map_sub,sub_eq_add_neg,←bracket]
  calc
    _ = (q * (star q * p) * body u + q * body v) * star q + q * body u * (-(star q*p)*star q) := by
      rw [a,e]
    _ = _ := by noncomm_ring

theorem world_deriv (h : DifferentiableAt ℝ Q t) (k : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1)
    (e : HasDerivAt A v t) :
    HasDerivAt (fun s => world (Q s) (A s)) (world (Q t) (v-crossProduct3 (angular Q t) (A t))) t := by
  let g := h.hasDerivAt
  have l := (g.fun_mul (body.hasFDerivAt.comp_hasDerivAt t e)).fun_mul (star_deriv g)
  exact (flat.hasFDerivAt.comp_hasDerivAt t l).congr_deriv
    (congrArg flat (derivative_algebra k.self_of_nhds (lie_algebra g k) (A t) v))

end Ricci5.ALE
