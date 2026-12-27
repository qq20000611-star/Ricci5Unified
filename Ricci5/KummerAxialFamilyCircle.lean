import Ricci5.KummerAxialFamilyPeriod

/-! # An admissible global even circle path for each trial phase -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

open Kummer.Main Main.Setup PeriodFrame
variable {s : Setup} {l : ℝ} {H : Triple}

def family (s : Setup) (T l : ℝ) (H : Triple) : BaseMetric.Path :=
  fun t y => s.period l H (stamp s.slab T t,(y : ℂ).arg)

theorem at_angle (d : Cut s.slab T) (h : H ∈ s.ball l) (t x : ℝ) :
    family s T l H t (Circle.exp x) = s.period l H (stamp s.slab T t,x) := by
  have m := stamp_mem d t
  obtain ⟨n,e⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x))
  unfold family
  rw [e]
  exact funext fun i => ((circ h i _ ⟨m.1,m.2.le⟩).int_mul n) x

theorem read_period (d : Cut s.slab T) (h : H ∈ s.ball l) (i : Fin 3) :
    (fun z => BaseMetric.period (family s T l H) z i) =
      read s.slab T (s.field l H i .v) := by
  funext z
  rw [BaseMetric.period,at_angle d h]
  rfl

theorem admissible (d : Cut s.slab T) (a : 0 < l) (h : H ∈ s.ball l) :
    BaseMetric.AdmissiblePeriod T s.p.α (family s T l H) := by
  constructor
  · intro t y
    exact strict (u:=(stamp s.slab T t,(y : ℂ).arg)) (stamp_mem d t) a h
  · intro t y
    obtain ⟨x,rfl⟩ : ∃ x, Circle.exp x = y := ⟨_,Circle.exp_arg y⟩
    rw [←Circle.exp_neg,at_angle d h,at_angle d h]
    have m := stamp_mem d t
    exact funext fun i => mirror h i (stamp s.slab T t,x) ⟨m.1,m.2.le⟩
  · intro z _ i
    rw [read_period d h i]
    obtain ⟨_,m,k⟩ := global h i
    exact regular d (field_regular h i).1 k m z

end Ricci5.AxialFamily
