import Ricci5.KummerA1Parts

/-! # Signed smoothing scales from normal linear forms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ}


structure Scale (u : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ u
  zero : u 0 = 0
  onAxis : ∀ z, u (axis z) = 0
  lip : ∀ z y, |u y - u z| ≤ 2 * ‖y.2 - z.2‖
  space : ∀ i z, X i u z = X i u 0

theorem sp_gap (z y : Y) (i : Ix) : |sp i y - sp i z| ≤ ‖y.2-z.2‖ := coord_le (y.2-z.2) i

theorem sp_normal (z : Y) {i : Ix} (j : i ≠ 0) : sp i (axis z) = 0 := by
  simp [sp,axis,axisPt,e,j]

theorem normal_scale {i : Ix} (n : i ≠ 0) : Scale (sp i) := by
  refine ⟨sp_smooth i,rfl,fun z => sp_normal z n,fun z y => ?_,by simp [X]⟩
  linarith [sp_gap z y i,norm_nonneg (y.2-z.2)]

theorem pair_scale {i j : Ix} (n : i ≠ 0) (m : j ≠ 0) : Scale (sp i + sp j) := by
  refine ⟨(sp_smooth i).add (sp_smooth j),add_zero 0,
    fun z => by simp [sp_normal z n,sp_normal z m],fun z y => ?_,?_⟩
  · simp only [Pi.add_apply,add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [sp_gap z y i,sp_gap z y j])
  intro r z
  have h : Smooth univ (sp i) := fun _ _ => (sp_smooth _).contDiffAt
  have p := h.padd (G:=sp j) (fun _ _ => (sp_smooth _).contDiffAt) (some r)
  rw [X,p (mem_univ z),p (mem_univ _)]
  simp

theorem Scale.dt (v : Scale u) : Dt u = fun _ => 0 := by
  ext z
  apply pd_eq v.smooth
  have h : (fun t => u (line z (dir none) t)) = fun _ => u z := by
    funext t
    have j := v.lip z (line z (dir none) t)
    simpa [time_line,sub_eq_zero] using j
  rw [h]
  exact hasDerivAt_const _ _

theorem Scale.size (v : Scale u) (z) : |u z| ≤ 2 * rad z := by
  simpa [v.onAxis,normal_gap] using v.lip (axis z) z

theorem Scale.reg (v : Scale u) (p : Fraction a) (S T R : ℝ) (n : ℕ) :
    Reg (cyl S T R) a n u := by
  have b : B (cyl S T R) u := B.of_bound (C:=2*R)
    fun z e => (v.size z).trans (by linarith [rad_lt e])
  have g : Smooth (cyl S T R) u := fun _ _ => v.smooth.contDiffAt
  have l : ∀ i, B (cyl S T R) (X i u) :=
    fun i => (B.const _ (X i u 0)).congr (fun _ _ => (v.space i _).symm)
  have t := tick_of_dt p (cyl_convex _ _ _) g b (by rw [v.dt]; exact B.const _ _)
  apply reg_of_order g ⟨b,osc_of_grad p g b t l⟩ (fun _ => t)
  rintro (_|i) k _
  · change Reg _ _ _ (Dt u)
    rw [v.dt]; exact Reg.const _ _ _ _
  exact (Reg.const _ _ _ (X i u 0)).congr (fun _ _ => (v.space i _).symm)

end Ricci5.Kummer.AxisChart
