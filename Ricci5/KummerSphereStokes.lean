import Ricci5.KummerPlaneStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Integration of exact forms in either affine chart of a sphere. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem plane_partition :
    ∃ f g : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z ≠ 0, f z + g (invPlane z) = 1 := by
  let g : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  let f := fun z : ℂ => if z = 0 then (1:ℝ) else 1 - g (invPlane z)
  refine ⟨f,g,?_,?_,g.contDiff,g.hasCompactSupport,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < (1/2:ℝ) by norm_num)] with x hx
      by_cases h : x = 0
      · simp [f,h]
      have e : g (invPlane x) = 0 := by
        apply g.zero_of_le_dist
        rw [dist_zero_right,invPlane,norm_inv]
        change 2 ≤ _
        exact (le_inv_comm₀ (by norm_num) (norm_pos_iff.mpr h)).mpr
          (by simpa only [one_div] using (mem_ball_zero_iff.mp hx).le)
      simp [f,h,e]
    · apply ((contDiffAt_const (c:=(1:ℝ))).sub ((g.contDiff (n:=⊤)).contDiffAt.comp z
        (plane_inv_smooth hz))).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with x hx
      simp [f,hx]
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 1)
    intro z hz
    by_contra h
    have hn : 1 < ‖z‖ := lt_of_not_ge (fun e => h (mem_closedBall_zero_iff.mpr e))
    have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have e : g (invPlane z) = 1 := by
      apply g.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff,invPlane,norm_inv]
      exact inv_le_one_of_one_le₀ hn.le
    exact hz (by simp [f,nz,e])
  · intro z hz
    simp [f,hz]

theorem sphere_stokes {a b : One ℂ ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ z ≠ 0, a z = pullOne invPlane b z) :
    Integrable (planeCurl a) ∧ (∫ z, planeCurl a z) = 0 := by
  obtain ⟨f,g,hf,cf,hg,cg,fg⟩ := plane_partition
  let u := fun z => f z • a z
  let v := fun z => g z • b z
  let w := pullOne invPlane v
  have hu : ContDiff ℝ ∞ u := hf.smul ha
  have hv : ContDiff ℝ ∞ v := hg.smul hb
  obtain ⟨iu,eu⟩ := plane_compact hu (cf.mono fun z hz e => hz (by simp [u,e]))
  obtain ⟨iw,ew⟩ := plane_compact_inv hv (cg.mono fun z hz e => hz (by simp [v,e]))
  have ne : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  have eq : planeCurl a =ᵐ[volume] fun z => planeCurl u z + planeCurl w z := by
    filter_upwards [ne] with z hz
    have localEq : a =ᶠ[𝓝 z] u+w := by
      filter_upwards [eventually_ne_nhds hz] with x hx
      have t : w x = g (invPlane x) • a x := by rw [hab x hx]; rfl
      rw [Pi.add_apply,t,show u x = f x • a x from rfl,←add_smul,fg x hx,one_smul]
    have du := hu.differentiable (by simp) z
    have dw := (pullOne_smoothAt (plane_inv_smooth hz) hv.contDiffAt).differentiableAt (by simp)
    change DifferentiableAt ℝ w z at dw
    simp only [planeCurl,dOne_apply (ha.differentiable (by simp) z),dOne_apply du,dOne_apply dw,
      localEq.fderiv_eq,fderiv_add du dw,add_apply]
    ring
  exact ⟨(iu.add iw).congr eq.symm,by rw [integral_congr_ae eq,integral_add iu iw,eu,ew,add_zero]⟩

end Ricci5.Kummer.Forms.IndependentMarking
