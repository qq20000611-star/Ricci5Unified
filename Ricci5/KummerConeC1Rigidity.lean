import Ricci5.KummerConeMeanValue
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A C¹ homogeneous Hodge field on the punctured four-dimensional
Euclidean cover is smooth there. The old two-ended maximum principle
therefore applies with just the regularity delivered by compactness. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Convolution
namespace Ricci5.Kummer.FlatCone
open Schauder
local notation "D" => LocalMetric.partialDeriv

theorem fixed_average_smooth (k : Kernel) {f : E → ℝ} (hf : Continuous f) {r : ℝ} (hr : r≠0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => avg k f x r) := by
  let c := -r
  let g (z : E) := f (c • z)
  have integ : LocallyIntegrable g (volume : Measure E) := (hf.comp (continuous_id.const_smul c)).locallyIntegrable
  have equal : (fun x => avg k f x r) = fun x => (k.val ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) (c⁻¹ • x) := by
    funext x
    simp [avg,MeasureTheory.convolution,g,smul_sub,smul_inv_smul₀ hr,c,add_comm]
  rw [equal]
  exact (k.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) k.smooth integ).comp
    (contDiff_id.const_smul (c⁻¹ : ℝ))

theorem smooth_of_c1_hodge {u : I → E → ℝ}
    (hc : ∀ j x, x≠0 → ContDiffAt ℝ 1 (u j) x)
    (he : ∀ x, x≠0 → rows (fun i j => D (u j) i x)=0) (j : I) {x : E} (hx : x≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (u j) x := by
  let h := ‖x‖/8
  have hh : 0<h := div_pos (norm_pos_iff.mpr hx) (by norm_num)
  have rad : 8*h=‖x‖ := by dsimp [h]; ring
  let ρ : ContDiffBump x := ⟨4*h,5*h,by linarith,by linarith⟩
  let v (k : I) (y : E) := ρ y*u k y
  have vg (k : I) {y : E} (hy : y∈ball x (4*h)) : v k =ᶠ[𝓝 y] u k := by
    filter_upwards [ρ.eventuallyEq_one_of_mem_ball hy] with z hz
    change ρ z=1 at hz
    simp [v,hz]
  have vreg (k : I) : ContDiff ℝ 1 (v k) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y=0
    · subst y
      have far : ρ.rOut<dist 0 x := by rw [dist_zero_left]; change 5*h<‖x‖; linarith
      have cut : v k =ᶠ[𝓝 (0:E)] (fun _ => 0) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds far] with z hz
        change ρ.rOut<dist z x at hz
        change ρ z*u k z=0
        rw [ρ.zero_of_le_dist hz.le,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq cut
    · exact ρ.contDiff.contDiffAt.mul (hc k y hy)
  have eqn (k : I) (y : E) (hy : y∈ball x h) : avg eta (v k) y h=massEta*v k y := by
    apply mean_value_c1 vreg y hh _ k
    intro t ht z hz
    let p := y+t • z
    have far : dist p x<4*h := by
      have first : dist p y=‖t • z‖ := by simp [p,dist_eq_norm]
      have l := dist_triangle p y x
      rw [first,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1] at l
      have hy' : dist y x<h := hy
      linarith [ht.2,mul_le_mul_of_nonneg_left hz ht.1.le]
    have pn : p≠0 := by
      intro ez
      rw [ez,dist_zero_left] at far
      linarith
    have d (i l : I) := LocalMetric.partial_germ_eq (vg l far) i
    change rows (fun i l => D (v l) i p)=0
    simpa only [d] using he p pn
  have field : u j =ᶠ[𝓝 x] (fun y => massEta⁻¹*avg eta (v j) y h) := by
    filter_upwards [ball_mem_nhds x hh] with y hy
    have hy' : y∈ball x (4*h) := ball_subset_ball (by linarith) hy
    rw [eqn j y hy,←mul_assoc,inv_mul_cancel₀ massEta_pos.ne',one_mul,(vg j hy').self_of_nhds]
  exact (contDiff_const.mul (fixed_average_smooth eta (vreg j).continuous hh.ne')).contDiffAt.congr_of_eventuallyEq field

theorem weighted_cone_kernel_zero_c1 {u : I → E → ℝ} {δ : ℝ}
    (hδ : -2<δ) (hδ' : δ<0) (hc : ∀ j x, x≠0 → ContDiffAt ℝ 1 (u j) x)
    (he : ∀ x, x≠0 → rows (fun i j => D (u j) i x)=0)
    (hg : ∀ j, ∃ C : ℝ, ∀ x, x≠0 → |u j x|≤C*Hopf.mass x^(δ/2)) : ∀ j x, x≠0 → u j x=0 :=
  weighted_cone_kernel_zero hδ hδ' (fun j _ hx => (smooth_of_c1_hodge hc he j hx).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) he hg

end Ricci5.Kummer.FlatCone
