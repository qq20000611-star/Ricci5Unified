import Ricci5.KummerCliffTwist
import Ricci5.KummerCliffInvolution

/-! # The action on the horizontal plane has a nonzero complementary component -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
open Spatial (unit)
variable [FlatShape] {v w : Spin} {i j k : Fin 4} {p : C2} {x y : Space4}

theorem variation (h : Mark.Band v) (i j k : Fin 4) (x : Space4) (b : ℝ)
    (e : ∀ r : ℝ, model v (x + r • unit k) i j = factor v (x + r • unit k) * (r*b)) :
    partialDeriv (fun y => model v y i j) k x = factor v x * b := by
  have a := along_unit (f:=fun y => model v y i j) x k 0
    (((regular h _).smooth i j).differentiableAt (by norm_num))
  simp only [e,zero_smul,add_zero] at a
  have c := along_unit (f:=factor v) x k 0 (factor_diff h _)
  simpa using a.unique (c.mul ((hasDerivAt_id' (0:ℝ)).mul_const b))

theorem skew_derivative (v : Spin) (i : Fin 4) (x : Space4) :
    partialDeriv (fun y => model v y 3 2) i x = 0 := by
  simp only [(mixed_coeffs v _).2.2.2.2,partialDeriv_const]

theorem twist_right (h : Mark.Band v) (t : ℝ) :
    firstKind (model v) (t • unit 0) 2 1 3 = -(factor v (t • unit 0) * t) := by
  have a := variation h 1 2 3 (t • unit 0) (-t) (by
    intro r
    rw [(mixed_coeffs v _).2.2.1]
    simp [Spatial.unit])
  have b := variation h 1 3 2 (t • unit 0) t (by
    intro r
    rw [(mixed_coeffs v _).2.2.2.1]
    simp [Spatial.unit])
  rw [firstKind,skew_derivative,a,b]
  ring

theorem twist_left (h : Mark.Band v) (t : ℝ) :
    firstKind (model v) (t • unit 1) 2 0 3 = factor v (t • unit 1) * t := by
  have a := variation h 0 2 3 (t • unit 1) t (by
    intro r
    rw [(mixed_coeffs v _).1]
    simp [Spatial.unit])
  have b := variation h 0 3 2 (t • unit 1) (-t) (by
    intro r
    rw [(mixed_coeffs v _).2.1]
    simp [Spatial.unit])
  rw [firstKind,skew_derivative,a,b]
  ring

theorem cross_image (h : Mark.Band v) (l : magnitude v = 1) :
    image (model v) 2 3 = -1 := by
  have r := regular h 0
  have a := along_ray 0 0 (f:=fun x => firstKind (model v) x 2 1 3)
    (by rw [zero_smul]; exact firstKind_diff r _ _ _)
  have b := along_ray 1 0 (f:=fun x => firstKind (model v) x 2 0 3)
    (by rw [zero_smul]; exact firstKind_diff r _ _ _)
  simp only [twist_right h,zero_smul] at a
  simp only [twist_left h,zero_smul] at b
  have d (i : Fin 4) :
      HasDerivAt (fun t : ℝ => factor v (t • unit i) * t) (1/2) 0 := by
    simpa [factor_zero l] using!
      ((along_ray (f:=factor v) i 0 (factor_diff h _)).mul (hasDerivAt_id' (0:ℝ)))
  rw [image,lowered_formula r]
  norm_num [a.unique (d 0).neg,b.unique (d 1),flat_origin h,dualPair,Matrix.mulVec,dotProduct]

theorem plucker_value (h : Mark.Band v) (l : magnitude v = 1) :
    plucker (image (model v)) = -4 := by
  obtain ⟨a,b,c⟩ := axes l 0 0
  simp at a b c
  have k := sectional h l
  change image (model v) 0 1 / (model v 0 0 0 * model v 0 1 1 - (model v 0 0 1)^2) = 4 at k
  simp [a,b,real_metric_symm (definite h 0) 0 1,c] at k
  rw [plucker,k,cross_image h l,(mixed_image h).1,(mixed_image h).2]
  ring

end Ricci5.Cliff
