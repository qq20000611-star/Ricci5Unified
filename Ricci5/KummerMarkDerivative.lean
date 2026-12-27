import Ricci5.KummerMarkSmooth

/-! # Invertibility of the spatial differential at every radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

namespace Band
variable (h : Band v)
include h

theorem go_deriv (x : C2) :
    HasFDerivAt (go v) (fderiv ℝ (go v) x) x :=
  (h.go_smooth.differentiable (by simp) _).hasFDerivAt

theorem back_deriv (x : C2) :
    HasFDerivAt (back v) (fderiv ℝ (back v) x) x :=
  (h.back_smooth.differentiable (by simp) _).hasFDerivAt

theorem back_go (x j : C2) :
    fderiv ℝ (back v) (go v x) (fderiv ℝ (go v) x j) = j := by
  have h₀ : back v ∘ go v = id := funext h.inverse
  have k := (h.back_deriv (go v x)).comp x (h.go_deriv x)
  rw [h₀] at k
  exact DFunLike.congr_fun (k.unique (hasFDerivAt_id _)) j

theorem go_back (x j : C2) :
    fderiv ℝ (go v) (back v x) (fderiv ℝ (back v) x j) = j := by
  have h₀ : go v ∘ back v = id := funext h.other
  have k := (h.go_deriv (back v x)).comp x (h.back_deriv x)
  rw [h₀] at k
  exact DFunLike.congr_fun (k.unique (hasFDerivAt_id _)) j

def frame (h : Band v) (x : C2) : C2 ≃L[ℝ] C2 :=
  ContinuousLinearEquiv.equivOfInverse _ _ (h.back_go x) (fun j => by
    have w := h.go_back (go v x) j
    rwa [h.inverse] at w)

end Band

end Ricci5.Mark
