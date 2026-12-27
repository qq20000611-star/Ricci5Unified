import Ricci5.KummerOutsideDistance
import Ricci5.KummerRadialProfile

/-! # Smooth bounded periodic gate with shrinking radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open Kummer.Radial
def gate (r : ℝ) (x : E) := 1 - cutoff ((ρ x)^2/r^2)

theorem gate_bound (x : E) (r : ℝ) : gate r x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (cutoff_le_one _),sub_le_self _ (cutoff_nonneg _)⟩

theorem gate_inside (p : 0 < r) (d : ρ x ≤ r) : gate r x = 0 := by
  rw [gate,cutoff_inner ((div_le_one (by positivity : 0 < r^2)).mpr
    (pow_le_pow_left₀ (Outer.physical.radius.nn x) d _)),sub_self]

theorem gate_outer (p : 0 < r) (d : 2*r ≤ ρ x) : gate r x = 1 := by
  rw [gate,cutoff_outer ((le_div_iff₀ (by positivity : 0 < r^2)).mpr
    (by nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*r) d 2])),sub_zero]

theorem gate_smooth (p : 0 < r) (d : 2*r < Outer.physical.ι) : ContDiff ℝ ∞ (gate r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : 2*r < ρ x
  · exact contDiffAt_const.congr_of_eventuallyEq ((Outer.physical.radius.cont.continuousAt.eventually
      (lt_mem_nhds h)).mono fun _ h => gate_outer p h.le)
  obtain ⟨v,k⟩ := Outer.local_radius (B:=Outer.physical) (lt_of_le_of_lt (not_lt.mp h) d)
  have c : ContDiff ℝ ∞ (fun y : E => ‖Outer.off (y-v)‖^2) := by
    apply ContDiff.norm_sq ℝ
    fun_prop
  apply ((show ContDiff ℝ ∞ (fun _ : E => (1:ℝ)) from contDiff_const).sub (cutoff_smooth.comp (c.div_const (r^2)))).contDiffAt.congr_of_eventuallyEq
  filter_upwards [k] with y e
  simp only [gate,ρ,e,Function.comp_apply]

end Ricci5.Outside
