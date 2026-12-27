import Ricci5.KummerMarkComponents
import Ricci5.KummerALEEndPull

/-! # Bilinear ALE metrics in the affine and marked charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.EHBolt
variable [FlatShape]

def affine (v : Spin) (p : C2) : Tensor := bil
  ⟨LinearMap.fst ℂ ℂ ℂ,verticalLinear p,
    EHBolt.momentum (magnitude v) p/(weight p.1)^2,1/(4*EHBolt.momentum (magnitude v) p)⟩

def cone (b : ℝ) (y : C2) : Tensor := bil
  ⟨y.1 • LinearMap.snd ℂ ℂ ℂ - y.2 • LinearMap.fst ℂ ℂ ℂ,
   star y.1 • LinearMap.fst ℂ ℂ ℂ + star y.2 • LinearMap.snd ℂ ℂ ℂ,
   ALE.rad b (flatNorm y)^2/(flatNorm y)^2,1/ALE.rad b (flatNorm y)^2⟩

def marked (v : Spin) (x : C2) : Tensor :=
  let L := fderiv ℝ (back v) x
  Kummer.Residual.bundle (fun j => (cone (magnitude v) (back v x) (L j)).comp L)
    (by intro y z; apply ContinuousLinearMap.ext; intro d; simp)
    (by intro r z; apply ContinuousLinearMap.ext; intro d; simp)

theorem affine_diag (v : Spin) (p j : C2) :
    affine v p j j = metricSquare (magnitude v) p j := by
  rw [affine,bil_diag]
  rfl

theorem cone_diag (b : ℝ) (y j : C2) : cone b y j j = ALE.uncutEnergy b y j := by
  rw [cone,bil_diag]
  rfl

theorem marked_apply (v : Spin) (x i j : C2) :
    marked v x i j = cone (magnitude v) (back v x)
      (fderiv ℝ (back v) x i) (fderiv ℝ (back v) x j) := rfl

theorem marked_diag (v : Spin) (x j : C2) : marked v x j j = length v x j := by
  rw [marked_apply,cone_diag,length]

theorem marked_symm (v : Spin) (x : C2) : Symm (marked v x) := by
  intro j k
  rw [marked_apply,marked_apply,cone,bil_symm]
theorem affine_symm (v : Spin) (p : C2) : Symm (affine v p) := by
  intro j k
  apply bil_symm
theorem euclid_symm : Symm euclid := by
  intro j k
  apply bil_symm

end Ricci5.Mark
