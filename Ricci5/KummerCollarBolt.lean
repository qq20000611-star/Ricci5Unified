import Ricci5.KummerCollarSquare

/-! # The affine formula holds in a full open neighborhood of the exceptional curve -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

open Kummer.EHBolt
variable {i d : Bool}

theorem near_bolt (h : Band v) (s : 0 < S) (k : radiusSq p ≤ S)
    (e : radiusSq p < 64 * scale v) (d : Bool) :
    cap S d v p = affine v p ∧ capShift S d v p = innerMap' d v p := by
  by_cases l : p.2 = 0
  · simp [cap,capShift,l]
  let a : C2 := (p.1,Kummer.root p.2)
  have m : a.2 ≠ 0 := root_ne_zero l
  have f : squareCover a = p := Prod.ext rfl (Kummer.root_sq p.2)
  have i : flatNorm (coverFlat d a) = radiusSq p := (radiusSq_cover _ _).symm.trans (congrArg _ f)
  have r := match_of S h (cover_lead d m) ((cover_encode d m).trans f)
  have k' := i.trans_le k
  have e' := i.trans_lt e
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := onto_square m x
    obtain ⟨y,rfl⟩ := onto_square m y
    rw [←cover_diff d m,←cover_diff d m,r.tensor]
    have g := leaves h s k' e' m x y
    rw [f] at g
    rw [cover_diff d m,cover_diff d m]
    exact g.symm
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨j,g,q⟩ := lifts h s k' e' w
  rw [f] at g
  rw [r.velocity,←q,cover_diff d m,g]

end Ricci5.Collar
