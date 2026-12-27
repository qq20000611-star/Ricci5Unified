import Ricci5.KummerCoordinateBasis
import Ricci5.KummerBoltFrameRead
import Ricci5.KummerCapTestEuler
import Ricci5.KummerMarkMatch
import Ricci5.KummerMarkPositive
import Ricci5.KummerALEPullback

/-! # Fixed real coordinates for arbitrary affine bilinear fields -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

def encode : C2 ≃L[ℝ] Space4 := RealCoordinates.components.toContinuousLinearEquiv

def expr (A : C2 → Form C2) (x : Space4) : Form Space4 :=
  (A (encode.symm x)).bilinearComp encode.symm.toContinuousLinearMap encode.symm.toContinuousLinearMap

theorem expr_apply (A : C2 → Form C2) (x y z : Space4) :
    expr A x y z = A (encode.symm x) (encode.symm y) (encode.symm z) := rfl

theorem expr_smooth {m : ℕ∞ω} (k : ContDiff ℝ m A) : ContDiff ℝ m (expr A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply Mark.linear_smooth
  intro u
  apply Mark.linear_smooth
  intro v
  simp only [expr_apply]
  exact (((k.comp encode.symm.contDiff).contDiffAt.clm_apply contDiffAt_const).clm_apply
    contDiffAt_const)

theorem inverse {M : Form Space4} (k : ∀ x, x ≠ 0 → 0 < M x x) : DualAt M M.inverse := by
  have inj : Function.Injective M.toLinearMap := by
    intro x y h
    change M x = M y at h
    by_contra e
    have t := k (x-y) (sub_ne_zero.mpr e)
    simp [map_sub,h] at t
  have f := Spatial.dual (Matrix.PosDef.one (n:=Fin 4) (R:=ℝ))
  have fin := (ContinuousLinearEquiv.equivOfInverse _ _ f.1 f.2).toLinearEquiv.finrank_eq
  let L := (LinearEquiv.ofBijective M.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fin).mp inj⟩).toContinuousLinearEquiv
  have hi : M.inverse = L.symm.toContinuousLinearMap := ContinuousLinearMap.inverse_equiv L
  rw [hi]
  exact ⟨L.symm_apply_apply,L.apply_symm_apply⟩

end Ricci5.BoltFrame
