import Ricci5.KummerMarkDefect
import Ricci5.KummerCapRescaledMetric

/-! # Simultaneous rescaling of phase, metric and bolt coordinates -/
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

open Kummer.CapScale

theorem dilate_momentum (r b : ℝ) (p : C2) :
    EHBolt.momentum (r^2*b) (dilate r p) = r^2 * EHBolt.momentum b p := by
  rw [EHBolt.momentum,EHBolt.momentum,fibreSquare,fibreSquare,←radiusSq_square,←radiusSq_square,dilate_radius,
    mul_pow,mul_pow,←mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg r)]

theorem dilate_scaleSq (r b : ℝ) (p : C2) :
    ALE.scaleSq (r^2*b) (dilate r p) = r^2 * ALE.scaleSq b p := by
  unfold ALE.scaleSq
  rw [add_comm,add_comm (fibreSquare p)]
  exact dilate_momentum r b p

theorem dilate_energy (k : 0 < r) (h : 0 < b) (p j : C2) :
    metricSquare (r^2*b) (dilate r p) (dilate r j) = r^2 * metricSquare b p j := by
  rw [metricSquare,metricSquare,dilate_momentum,energy,energy,dilate_vertical]
  simp only [dilate,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  field_simp [k.ne',(momentum_pos h p).ne',(weight_pos p.1).ne']

theorem Band.dilate_affine (h : Band v) (k : 0 < r) (p i j : C2) :
    affine (r^2 • v) (dilate r p) (dilate r i) (dilate r j) =
      r^2 * affine v p i j := by
  have e : dilate r i + dilate r j = dilate r (i+j) := by simp [dilate,smul_add]
  rw [(affine_symm _ _).polar,(affine_symm v _).polar,e]
  simp only [affine_diag,magnitude_scale v (sq_pos_of_pos k),dilate_energy k h.pos]
  ring

omit [FlatShape] in
theorem dilate_square (r : ℝ) (p : C2) :
    squareCover (p.1,r • p.2) = dilate r (squareCover p) := by
  simp [squareCover,dilate,Complex.real_smul,mul_pow]

end Ricci5.Mark
