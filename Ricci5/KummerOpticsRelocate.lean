import Ricci5.KummerOpticsTime

/-! # Parabolic time change from an arbitrary scale into a recentered observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Reading (Admits early start center)
open Microscope (atTime)
variable {S s v u : ℝ} {p : Ultrafilter I} {σ δ τ R₀ D : I → ℝ}

structure Timed (l : Filter I) (T : ℝ) (D σ δ : I → ℝ) (z : Y) : Prop where
  pos : ∀ᶠ n in l, 0 < δ n
  member : z ∈ slab T
  maps : ∀ᶠ v in joint l T z, atTime (σ v.1) (δ v.1) v.2 ∈ Icc 0 (D v.1)

structure Target (l : Filter I) (D σ δ τ R₀ : I → ℝ) (z : Y) (r : ℝ) : Prop where
  valid : ∀ᶠ i in l, Admits (D i) (R₀ i) (τ i)
  mark : ∀ᶠ i in l, τ i = atTime (σ i) (δ i) z
  ratio : Tendsto (fun i => δ i/R₀ i) l (𝓝 r)

namespace Target
variable (h : Target l D σ δ τ R₀ z r)
include h

theorem start_limit (g : Tendsto (fun n => center (D n) (R₀ n) (τ n)) l (𝓝 t)) :
    Tendsto (fun i => offset (D i) (R₀ i) (τ i) (σ i)) l (𝓝 (t-r^2*z.1)) := by
  apply (g.sub ((h.ratio.pow 2).mul_const z.1)).congr'
  filter_upwards [h.valid,h.mark] with i a e
  exact (delay_eq a.pos e).symm

theorem lands (k : Timed l T D σ δ z) :
    Lens.lands l T 1 (fun i => offset (D i) (R₀ i) (τ i) (σ i))
      (fun i => (δ i/R₀ i)^2) z := by
  have a : Tendsto (fun v : I × Y => v.2.1) (joint l T z) (𝓝 z.1) :=
    continuousAt_fst.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  have d := (((h.ratio.comp (joint_fst (T:=T) (z:=z))).pow 2).mul (a.sub_const z.1)).abs
  rw [sub_self,mul_zero,abs_zero] at d
  unfold Lens.lands
  filter_upwards [k.maps,joint_fst.eventually h.valid,joint_fst.eventually h.mark,
    d.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with v m u e b
  rw [clock_eq u.pos]
  apply time_margin u m
  rw [e,Microscope.atTime,Microscope.atTime,add_sub_add_left_eq_sub,←mul_sub]
  change |(δ v.1/R₀ v.1)^2*(v.2.1-z.1)| < _ at b
  rw [div_pow,div_mul_eq_mul_div,abs_div,abs_of_pos (sq_pos_of_pos u.pos),
    div_lt_iff₀ (sq_pos_of_pos u.pos)] at b
  linarith

end Target

end Ricci5.Optics
