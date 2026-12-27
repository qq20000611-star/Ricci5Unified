import Ricci5.KummerMarkMetric

/-! # Strict positivity before splicing on both sides of the bolt -/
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

def Positive (H : Tensor) := ∀ j : C2, j ≠ 0 → 0 < H j j

theorem flat_positive : Positive euclid := by
  intro j d
  rw [euclid_diag]; exact flatNorm_positive d

theorem cone_positive (h : 0 < b) (d : 0 < flatNorm x) : Positive (cone b x) := by
  intro j p
  rw [cone_diag]
  have f := sq_pos_of_pos (ALE.rad_pos h (flatNorm x))
  have i := div_pos f (sq_pos_of_pos d)
  have r := div_pos zero_lt_one f
  have u := mul_pos d (flatNorm_positive p)
  rw [←flat_lagrange_identity] at u
  by_cases a : 0 < Complex.normSq (CanonicalForm.area x j)
  · exact add_pos_of_pos_of_nonneg (mul_pos i a) (mul_nonneg r.le (Complex.normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg i.le (Complex.normSq_nonneg _))
      (mul_pos r (by linarith only [u,a]))

theorem Band.affine_positive (h : Band v) (p : C2) : Positive (affine v p) := by
  intro j d
  rw [affine_diag]
  exact energy_positive (momentum_pos h.pos p) zero_lt_one p d

theorem Band.marked_positive (h : Band v) (d : 0 < flatNorm x) : Positive (marked v x) := by
  intro j p
  rw [marked_apply]
  apply cone_positive h.pos (by rwa [h.back_mass])
  intro e
  apply p
  rw [←h.go_back x j,e,map_zero]

end Ricci5.Mark
