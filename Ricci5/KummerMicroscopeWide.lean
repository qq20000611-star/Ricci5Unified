import Ricci5.KummerMicroscopeFar
import Ricci5.KummerMicroscopePhase

/-! # Observations outside the square-root transition radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

open Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T : ℝ}
  {A : I → Stage L} {a : ∀ n, Focus (A n)} {σ δ : I → ℝ} {o : Spin}

def actual (a : Focus i) (s r : ℝ) (z : Y) :=
  i.path (atTime s r z) (Circle.exp (angle a.u r z))

def reduced (a : Focus i) (s r : ℝ) (z : Y) :=
  (r^2)⁻¹ • actual a s r z

structure Wide (l : Filter I) (a : ∀ n, Focus (A n)) (σ δ : I → ℝ) (T : ℝ) (z : Y) : Prop where
  pos : ∀ᶠ n in l, 0 < δ n
  small : Tendsto (fun n => (A n).l) l (𝓝[>] 0)
  tiny : Tendsto (fun n => (a n).mass / δ n^2) l (𝓝 0)
  delay : ∃ C : ℝ, ∀ᶠ n in l, |σ n - (a n).t| ≤ C * δ n^2
  lands : ∀ᶠ v in joint l T z, atTime (σ v.1) (δ v.1) v.2 ∈ Icc 0 (A v.1).T

namespace Wide
variable (g : Wide l a σ δ T z)
include g

theorem local_box :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ D ∈ 𝓝[slab T] z, ∀ᶠ n in l, 0 < δ n ∧
      ∀ y ∈ D, atTime (σ n) (δ n) y ∈ Icc 0 (A n).T ∧
        Close (a n).pin (atPin L (σ n) (δ n) (a n).u y) (C*δ n) := by
  obtain ⟨B,e⟩ := g.delay
  let C := |B| + |z.1| + |z.2 0| + 2
  have d : 1 ≤ C := by unfold C; linarith [abs_nonneg B,abs_nonneg z.1,abs_nonneg (z.2 0)]
  obtain ⟨U,q,D,m,h⟩ := Filter.mem_prod_iff.mp g.lands
  let V : Set Y := {y | |y.1| < |z.1|+1 ∧ |y.2 0| < |z.2 0|+1}
  have j : IsOpen V := (isOpen_lt (by fun_prop : Continuous fun y : Y => |y.1|)
    continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun y : Y => |y.2 0|) continuous_const)
  have f : z ∈ V := ⟨lt_add_one _,lt_add_one _⟩
  refine ⟨C,d,D ∩ V,inter_mem m (mem_nhdsWithin_of_mem_nhds (j.mem_nhds f)),?_⟩
  filter_upwards [e,q,g.pos] with n b u t
  refine ⟨t,fun y i => ⟨@h (n,y) ⟨u,i.1⟩,?_⟩⟩
  obtain ⟨r,s⟩ := i.2
  have r' : B+|y.1| ≤ C^2 := by
    have : B+|y.1| ≤ C := by unfold C; linarith [le_abs_self B,abs_nonneg (z.2 0)]
    nlinarith
  have s' : |y.2 0| ≤ C := by unfold C; linarith [abs_nonneg B,abs_nonneg z.1]
  constructor
  · simp only [Focus.pin,atPin,angle,add_sub_cancel_left,abs_mul,abs_of_pos t]
    rw [mul_comm C]; exact mul_le_mul_of_nonneg_left s' t.le
  simp only [Focus.pin,atPin,atTime,add_sub_add_left_eq_sub]
  rw [add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (δ n)),mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right r' (sq_nonneg (δ n))]

end Wide

end Ricci5.Microscope
