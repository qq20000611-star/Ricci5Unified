import Ricci5.KummerUntwistHeat

/-! # The derivative range of a fixed twist has compact closure -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

variable (h : Mark.Band P.1)
include h

theorem far :
    ∃ R : ℝ, ∃ D : End, ∀ x, R < ‖lateral x‖ → jacobian P x = D := by
  by_cases a : 0 < P.2
  · let v := Twisted.param P
    let L := Kummer.Forms.rotate (PeriodFrame.lift v)
    refine ⟨Real.sqrt (2*PeriodFrame.magnitude v),lift L,fun x k => ?_⟩
    have e : 2*PeriodFrame.magnitude v < flatNorm (lateral x) :=
      (Real.sqrt_lt_sqrt_iff (mul_nonneg (by norm_num) (Twisted.allowed h a).pos.le)).mp
        (k.trans_le (Horizon.norm_limit _))
    have u : wind P =ᶠ[𝓝 (lateral x)] L := by
      rw [show wind P = Mark.go v from funext fun _ => ite_eq_left a]
      exact ((Twisted.allowed h a).outer e).1
    rw [jacobian,differential ((forward h _).differentiableAt (by simp)),u.fderiv_eq,L.fderiv]
  refine ⟨0,lift (ContinuousLinearMap.id ℝ C2),fun x _ => ?_⟩
  rw [jacobian,differential ((forward h _).differentiableAt (by simp)),
    show wind P = id from funext fun _ => ite_eq_right a,fderiv_id]

theorem compact : ∃ K : Set End, IsCompact K ∧ ∀ x, jacobian P x ∈ K := by
  obtain ⟨R,D,m⟩ := far h
  let g := fun q : C2 => jacobian P (flat (q,0))
  have a : Continuous g := (continuous_iff_continuousAt.mpr fun x => (jet h x).continuousAt).comp
    (by fun_prop : Continuous (fun q : C2 => flat (q,0)))
  refine ⟨_,((isCompact_closedBall (0:C2) R).image a).insert D,fun x => ?_⟩
  rcases lt_or_ge R ‖lateral x‖ with k|k
  · exact Or.inl (m x k)
  refine Or.inr ⟨lateral x,by rwa [Metric.mem_closedBall,dist_zero_right],?_⟩
  unfold g jacobian
  rw [differential ((forward h _).differentiableAt (by simp)),
    differential ((forward h _).differentiableAt (by simp)),lateral,lateral,flat.symm_apply_apply]

end Ricci5.Untwist
