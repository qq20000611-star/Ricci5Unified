import Ricci5.KummerAxialFamilySpatial

/-! # Boundary time derivatives of the translated phase -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

theorem time (d : Cut p T) (a : Terminal.Classical p U) (m : z ∈ slab T) :
    HasDerivWithinAt (fun t => read p T (U .v) (t,z.2)) (read p T (U .t) z)
      (Icc 0 T) z.1 := by
  have l : MapsTo (fun t => p.t₀ + t) (Icc 0 T) p.I := by
    intro t j
    change p.t₀ + t ∈ p.I
    rw [←stamp_on p j]
    exact ⟨(stamp_mem d t).1,(stamp_mem d t).2.le⟩
  have h := (a.time (z.2 0) _ (l m)).comp z.1
    (((hasDerivAt_id' z.1).const_add p.t₀).hasDerivWithinAt) l
  change HasDerivWithinAt _ (U .t (stamp p T z.1,z.2 0)) _ _
  rw [stamp_on p m]
  rw [mul_one] at h
  apply h.congr
  · intro t b
    change U .v (stamp p T t,_) = _
    rw [stamp_on p b]; rfl
  · change U .v (stamp p T z.1,_) = _
    rw [stamp_on p m]; rfl

theorem time_rate (d : Cut p T) (a : Terminal.Classical p U) (m : z ∈ slab T) :
    rate T (read p T (U .v)) z = read p T (U .t) z :=
  (time d a m).derivWithin (uniqueDiffOn_Icc d.pos _ m)

end Ricci5.AxialFamily
