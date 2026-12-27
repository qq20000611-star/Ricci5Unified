import Ricci5.KummerBaseMetricHeat
import Ricci5.KummerMainMaterialFixed

/-! # Finite closed subintervals of the phase strip in parabolic coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

structure Cut (p : Params) (T : ℝ) : Prop where
  pos : 0 < T
  final : p.t₀ + T < p.T

def stamp (p : Params) (T t : ℝ) := p.t₀ + max 0 (min T t)
def point (p : Params) (T : ℝ) (z : Y) : Point := (stamp p T z.1,z.2 0)
def read (p : Params) (T : ℝ) (f : Fn) : Field := f ∘ point p T

theorem stamp_on (p : Params) (h : t ∈ Icc 0 T) : stamp p T t = p.t₀ + t := by
  rw [stamp,min_eq_right h.2,max_eq_right h.1]

theorem stamp_mem (d : Cut p T) (t : ℝ) : stamp p T t ∈ Ico p.t₀ p.T := by
  unfold stamp
  exact ⟨le_add_of_nonneg_right (le_max_left _ _),
    (add_le_add_right (max_le d.pos.le (min_le_left T t)) _).trans_lt d.final⟩

theorem inside (d : Cut p T) (z : Y) : point p T z ∈ p.strip :=
  ⟨(stamp_mem d _).1,(stamp_mem d _).2.le⟩

theorem near (m : z ∈ slab T) (n : y ∈ slab T) (a : Near z y r) :
    Close (point p T z) (point p T y) r := by
  constructor
  · exact (AxisHeat.coord_le (y.2-z.2) 0).trans a.space
  · change |stamp p T y.1 - stamp p T z.1| ≤ _
    rw [stamp_on p n,stamp_on p m,add_sub_add_left_eq_sub]
    exact a.time

end Ricci5.AxialFamily
