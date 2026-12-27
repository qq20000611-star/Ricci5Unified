import Ricci5.KummerReadingRestore

/-! # Recovering the initial parabolic face without extending time -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

theorem region_zero (r : ℝ) : region (early r 0) ∈ 𝓝[slab 1] (0,(0:E)) := by
  rw [at_zero]
  have d : closedBall (0:E) 1 ∈ 𝓝 (0:E) := closedBall_mem_nhds _ one_pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (continuousAt_snd d)]
    with z h e using ⟨h,e⟩

theorem recover_zero (m : 0 < r) (k : Fraction α) (h : 0 < M)
    (a : ∀ᶠ i in l, Measured α M (u i) r x 0 (f i) (g i) (v i)) :
    Controlled l 1 α f (0,x) := by
  have q : Lens.Strong l 1 1 α (fun i => reverse 0 (start (u i) r 0) r x) (0,x)
      ((reverse 0 (start 1 r 0) r x).act (0,x)) := by
    simp only [reverse,Admits.begins (at_zero r),sub_zero,zero_div]
    exact Lens.zooms k tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (Lens.initial 1 (v:=fun _ => (r⁻¹)^2) (z:=(0,x)) tendsto_const_nhds
        (by simp) (Eventually.of_forall fun _ => sq_nonneg _))
  rw [zoom_early] at q
  have w := unit_envelope (region_zero r) a
  have e := restore (d:=0) h m k (q.jet (w.bound k) k one_pos)
  have j : (fun i => f i ∘ Puncture.slide 0) = f := by
    funext i y
    simp [Puncture.slide]
  rw [j] at e
  exact (e.bound k).lower.value.drop k.pos k.lt.le

theorem vanishes (d : Tendsto v l (𝓝 0)) (m : ∀ᶠ i in l, Admits (u i) r t)
    (a : ∀ᶠ i in l, Measured α M (u i) r x t (f i) (g i) (v i)) (h : 0 < M) :
    Tendsto (fun i => g i (t,x)) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ (by
    simpa using d.const_mul (M/r^2) : Tendsto (fun i => M/r^2 * v i) l (𝓝 0))
  filter_upwards [m,a] with i u e using e.force u h

end Ricci5.Reading
