import Ricci5.KummerCliffHorizontal

/-! # Horizontal curvature of the rescaled metric on the exceptional sphere -/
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

omit [FlatShape] in
theorem along_unit {f : Space4 → ℝ} (x : Space4) (i : Fin 4) (t : ℝ)
    (k : DifferentiableAt ℝ f (x + t • unit i)) :
    HasDerivAt (fun r : ℝ => f (x + r • unit i))
      (partialDeriv f i (x + t • unit i)) t := by
  have u : HasDerivAt (fun r : ℝ => x + r • unit i) (unit i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (unit i)).const_add x
  exact k.hasFDerivAt.comp_hasDerivAt t u

omit [FlatShape] in
theorem along_ray {f : Space4 → ℝ} (i : Fin 4) (t : ℝ)
    (k : DifferentiableAt ℝ f (t • unit i)) :
    HasDerivAt (fun r : ℝ => f (r • unit i)) (partialDeriv f i (t • unit i)) t := by
  simpa using along_unit (f:=f) 0 i t (by simpa)

theorem ray_eq (l : magnitude v = 1) (t : ℝ) :
    model v (t • unit 0) 1 1 = 1/(1+t^2)^2 ∧
    model v (t • unit 1) 0 0 = 1/(1+t^2)^2 := by
  exact ⟨by simpa using (axes l t 0).2.1, by simpa using (axes l 0 t).1⟩

theorem right_ray (h : Mark.Band v) (l : magnitude v = 1) (t : ℝ) :
    firstKind (model v) (t • unit 0) 0 1 1 = 2*t/(1+t^2)^3 := by
  have a := along_unit (f:=fun x => model v x 1 0) (t • unit 0) 1 0
    (((regular h _).smooth _ _).differentiableAt (by norm_num))
  simp only [(axes l _ _).2.2,zero_smul,add_zero] at a
  have z := a.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have b := along_ray (f:=fun x => model v x 1 1) 0 t
    (((regular h _).smooth _ _).differentiableAt (by norm_num))
  simp only [(ray_eq l _).1] at b
  have c := b.unique ((hasDerivAt_const t (1:ℝ)).div
    ((((hasDerivAt_id' t).pow 2).const_add (1:ℝ)).pow 2) (by positivity))
  rw [firstKind,z,c]
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem left_ray (h : Mark.Band v) (l : magnitude v = 1) (t : ℝ) :
    firstKind (model v) (t • unit 1) 0 0 1 = -(2*t/(1+t^2)^3) := by
  have b := along_ray (f:=fun x => model v x 0 0) 1 t
    (((regular h _).smooth _ _).differentiableAt (by norm_num))
  simp only [(ray_eq l _).2] at b
  have c := b.unique ((hasDerivAt_const t (1:ℝ)).div
    ((((hasDerivAt_id' t).pow 2).const_add (1:ℝ)).pow 2) (by positivity))
  rw [firstKind,c,show (fun x => model v x 0 1) = fun x => model v x 1 0 from
    funext fun x => real_metric_symm (definite h x) 0 1]
  simp only [Pi.pow_apply]
  field_simp
  ring

omit [FlatShape] in
theorem slope_two : HasDerivAt (fun t : ℝ => 2*t/(1+t^2)^3) 2 0 := by
  simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)).div
    ((((hasDerivAt_id' (0:ℝ)).pow 2).const_add (1:ℝ)).pow 3) (by simp))

theorem sectional (h : Mark.Band v) (l : magnitude v = 1) :
    coordinateSectional (model v) 0 0 1 = 4 := by
  have r := regular h 0
  have a := along_ray 0 0 (f:=fun x => firstKind (model v) x 0 1 1)
    (by rw [zero_smul]; exact firstKind_diff r _ _ _)
  have b := along_ray 1 0 (f:=fun x => firstKind (model v) x 0 0 1)
    (by rw [zero_smul]; exact firstKind_diff r _ _ _)
  simp only [right_ray h l,zero_smul] at a
  simp only [left_ray h l,zero_smul] at b
  obtain ⟨e,f,g⟩ := axes l 0 0
  simp at e f g
  change lowered (model v) 0 0 1 0 1 / (model v 0 0 0 * model v 0 1 1 - (model v 0 0 1)^2) = 4
  rw [lowered_formula r,real_metric_symm r.at_point 0 1,e,f,g]
  norm_num [a.unique slope_two,b.unique slope_two.neg,flat_origin h,
    dualPair,Matrix.mulVec,dotProduct]

end Ricci5.Cliff
