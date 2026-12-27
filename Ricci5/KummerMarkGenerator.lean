import Ricci5.KummerMarkOuter

/-! # Geometric horizontal generators in fixed physical coordinates -/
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

def generator (v w : Spin) (x : C2) :=
  arm v w (back v x) -
    fderiv ℝ (go v) (back v x) (ALE.coverShift (magnitude v) (spin v w) (back v x))

def length (v : Spin) (x j : C2) :=
  ALE.uncutEnergy (magnitude v) (back v x) (fderiv ℝ (back v) x j)

namespace Band
variable (h : Band v)
include h

theorem inner_generator (e : flatNorm x < magnitude v) (w : Spin) :
    generator v w x = -ALE.coverShift (magnitude v) (spin v w) x := by
  obtain ⟨l,r⟩ := h.inner e
  rw [generator,r.eq_of_nhds,id_eq,h.arm_inner e,l.fderiv_eq,fderiv_id,zero_sub]
  rfl

theorem inner_length (e : flatNorm x < magnitude v) (j : C2) :
    length v x j = ALE.uncutEnergy (magnitude v) x j := by
  rw [length,(h.inner e).2.fderiv_eq,fderiv_id,(h.inner e).2.eq_of_nhds]
  rfl

theorem outer_generator (e : 2*magnitude v < flatNorm x) (w : Spin) :
    generator v w x = rotate (lift v)
      (ALE.tiltError (magnitude v) (spin v w) (rotate (star (lift v)) x)) := by
  have a : 2*magnitude v < flatNorm (back v x) := by rwa [h.back_mass]
  rw [generator,h.rotation a,(h.outer a).1.fderiv_eq,ContinuousLinearMap.fderiv,
    ←map_sub,ALE.shift_error,(h.outer e).2.eq_of_nhds]

theorem outer_length (e : 2*magnitude v < flatNorm x) (j : C2) :
    length v x j = ALE.uncutEnergy (magnitude v) (rotate (star (lift v)) x)
      (rotate (star (lift v)) j) := by
  rw [length,(h.outer e).2.eq_of_nhds,(h.outer e).2.fderiv_eq,ContinuousLinearMap.fderiv]

end Band

end Ricci5.Mark
