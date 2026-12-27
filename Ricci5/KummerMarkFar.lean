import Ricci5.KummerMarkGenerator

/-! # Exact fourth order exterior defects for the marked tensors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.Residual (ray line ray_zero ray_tendsto)
variable [FlatShape]

theorem isometry (u : Quaternion.normSq q = 1) (x : C2) : flatNorm (rotate q x) = flatNorm x := by
  rw [←quat_norm,rotate_quat,map_mul,u,one_mul,quat_norm]

def vectorTail (v w : Spin) (ε : ℝ) (x : C2) :=
  rotate (lift v) (ALE.endVector ε (spin v w) (rotate (star (lift v)) x))
def metricTail (v : Spin) (ε : ℝ) (x j : C2) :=
  ALE.endMetric ε (rotate (star (lift v)) x) (rotate (star (lift v)) j)

namespace Band
variable (h : Band v)
include h

theorem vector_tail (k : 0 < r) (e : 2*magnitude v < flatNorm (r • x)) (w : Spin) :
    generator v w (r • x) =
      (magnitude v ^ 2/r^4*r) • vectorTail v w (magnitude v ^ 2/r^4) x := by
  have p : 0 < flatNorm x := by
    rw [Annular.flatNorm_scale] at e
    exact pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<2) h.pos).trans e) (sq_nonneg _)
  rw [h.outer_generator e,map_smul,ALE.shift_scale k (by rwa [isometry h.star_unit]),map_smul]
  rfl

theorem metric_tail (k : 0 < r) (e : 2*magnitude v < flatNorm (r • x)) (j : C2) :
    length v (r • x) j - flatNorm j =
      magnitude v ^ 2/r^4 * metricTail v (magnitude v ^ 2/r^4) x j := by
  have p : 0 < flatNorm x := by
    rw [Annular.flatNorm_scale] at e
    exact pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<2) h.pos).trans e) (sq_nonneg _)
  rw [h.outer_length e,map_smul,←isometry h.star_unit j]
  exact ALE.metric_scale k (by rwa [isometry h.star_unit]) _ _

end Band

end Ricci5.Mark
