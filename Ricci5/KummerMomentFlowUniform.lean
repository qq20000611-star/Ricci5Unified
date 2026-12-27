import Ricci5.KummerMomentFlowSample

/-! # Uniform convergence on both compact angular sectors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open MeasureTheory Metric
open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame Transverse
open ALE (rad Spin)
open EguchiHanson.AngularForms
open Kummer.PeriodFrame (magnitude)

variable {I : Type*} {l : Filter I} {p : Ultrafilter I} {b : ℝ} {β : I → ℝ}
    {H W : I → Sections} {A B : Sections} {v : Spin} {V : I → Spin}
    {q : EulerShell} {d : Bool} {x : Space4} {X : I → Space4}

variable [FlatShape]

omit [FlatShape] in
theorem constant (l : Filter I) (h : Eligible A) : Varies l (fun _ => A) A :=
  fun d _ => ((h.2 d).tendsto _).comp tendsto_snd

theorem Varies.uniform (k : Varies p H A) (h : Eligible A) (m : 0 < b)
    (g : Tendsto β p (𝓝 b)) (J : Kernel) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in p, ∀ x ∈ band,
      |sample J (side x) (β i) (H i) x - sample J (side x) b A x| ≤ ε := by
  have s (d : Bool) : ∀ᶠ i in p, ∀ x ∈ sector d,
      |sample J d (β i) (H i) x - sample J d b A x| ≤ ε := by
    apply Cylinder.sweep (compact_sector d)
    intro u y t c _
    have a : den d y ≠ 0 := by
      have j : (1:ℝ)/2 ≤ (den d y)^2 := t.2
      intro w; rw [w] at j; norm_num at j
    have f := k.sample_limit m a g c J
    have l := (constant (p : Filter I) h).sample_limit (X:=u) (β:=fun _ => b) m a tendsto_const_nhds c J
    have w := (f.sub l).abs
    rw [sub_self,abs_zero] at w
    exact w.eventually (ge_mem_nhds e)
  filter_upwards [eventually_all.mpr s] with i w x a using w _ _ (sector_side a)

theorem Varies.dominated (k : Varies p H A) (h : Eligible A) (m : 0 < b)
    (s : Real.sqrt b ≤ 1/144) (g : Tendsto β p (𝓝 b))
    (a : ∀ᶠ i in p, Eligible (H i) ∧ 0 < β i ∧ Real.sqrt (β i) ≤ 1/144)
    (J : Kernel) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in p, ∀ᵐ q ∂VolumeRead.fixed,
      |J.test (β i) (material (H i)) q - J.test b (material A) q| ≤ ε*weight q := by
  filter_upwards [a,k.uniform h m g J e] with i y w
  filter_upwards [VolumeRead.ae_chart] with q v
  by_cases t : coords q ∈ band
  · refine le_trans ?_ (le_mul_of_one_le_right e.le (weight_ge q t))
    rw [Kernel.test,Kernel.test,BoltFrame.adapted y.1.1 y.2.1 v.1 (side (coords q)),
      BoltFrame.adapted h.1 m v.1 (side (coords q))]
    exact w _ t
  rw [J.away m s v t,J.away y.2.1 y.2.2 v t,sub_zero,abs_zero]
  exact mul_nonneg e.le (weight_nn q)

end Ricci5.MomentFlow
