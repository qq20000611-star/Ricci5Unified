import Ricci5.KummerMarkWindow
import Ricci5.KummerB4Frame
import Ricci5.KummerHermitianForms

/-! # Real symmetric forms from the complex coframes of the resolution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

abbrev Tensor := Kummer.Residual.Form C2

variable [FlatShape]

def bil (H : HermitianCoframe) : Tensor :=
  Kummer.Residual.bundle (fun x => Kummer.Residual.bundle (fun y => (H.pair x y).re)
    (by intro y z; rw [H.add_right,Complex.add_re])
    (by intro r y; rw [←Complex.coe_smul,H.smul_right,Complex.re_ofReal_mul,smul_eq_mul]))
    (by
      intro x y
      apply ContinuousLinearMap.ext
      intro z
      simp only [Kummer.Residual.bundle_apply,add_apply,
        ←H.hermitian z,Complex.star_def,Complex.conj_re,H.add_right,Complex.add_re])
    (by
      intro r x
      apply ContinuousLinearMap.ext
      intro z
      simp only [Kummer.Residual.bundle_apply,smul_apply,
        ←H.hermitian z,Complex.star_def,Complex.conj_re,←Complex.coe_smul,H.smul_right,
        Complex.re_ofReal_mul,smul_eq_mul])

theorem bil_symm (H : HermitianCoframe) (x y : C2) : bil H x y = bil H y x := by
  change (H.pair x y).re = (H.pair y x).re
  rw [←H.hermitian,Complex.star_def,Complex.conj_re]

theorem bil_diag (H : HermitianCoframe) (x : C2) : bil H x x = H.square x := by
  change (H.pair x x).re = _
  rw [H.diagonal,Complex.ofReal_re]

def euclid : Tensor := bil euclideanFrame

theorem euclid_diag (x : C2) : euclid x x = flatNorm x := by
  rw [euclid,bil_diag]
  simp [euclideanFrame,HermitianCoframe.square,flatNorm]

end Ricci5.Mark
