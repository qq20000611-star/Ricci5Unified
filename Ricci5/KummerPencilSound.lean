import Ricci5.KummerPencilDefinite

/-! # Positivity and symmetry across axial and temporal directions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

namespace Sheet

structure Sound (H : Sheet X) (b : Spin) (x : X) : Prop where
  regular : H.Regular b x
  positive : Positive (H.metric (b,x))
  sym : ∀ᶠ y in 𝓝 (b,x), ∀ l r, H.metric y l r = H.metric y r l

theorem block_pos {G : Form X} (m : Positive G) : Positive (block 1 G) := by
  rintro ⟨s,x⟩ k
  change 0 < 1*s*s + G x x
  by_cases h : x = 0
  · subst x
    have : s ≠ 0 := by rintro rfl; exact k rfl
    simpa [sq] using sq_pos_of_ne_zero this
  rw [one_mul]
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (m _ h)

theorem product_def (H : Sheet X) (p : Spin × X) :
    H.product p = block 1 0 + Foliation.embed (H.metric p) :=
  congrFun (Foliation.stack_eq (fun _ : Space X => H.metric p)) 0

theorem smooth_product (r : H.Regular b x) : ContDiffAt ℝ ∞ H.product (b,x) := by
  rw [show H.product = _ from funext (product_def H)]
  exact contDiffAt_const.add (Foliation.embed.contDiff.contDiffAt.comp _ r.1)

namespace Sound
variable (d : H.Sound b x)
include d

omit [FiniteDimensional ℝ X] in
theorem point : H.metric (b,x) = (H.metric (b,x)).flip := by
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  exact d.sym.self_of_nhds p

theorem joint : ∀ᶠ p in 𝓝 (b,x), ∀ y z, H.product p y z = H.product p z y := by
  filter_upwards [d.sym] with p s y z
  rw [product,block_apply,block_apply,s]
  ring
end Sound

namespace Sound
variable (d : H.Sound u.value x)
include d

theorem background : (H.back u x).Sym := by
  refine spatial_sym ((smooth (smooth_product d.regular)).of_le (by simp)) ?_
  have c : ContinuousAt (fun p : Space X => (u.curve p.1,p.2)) (0,x) := by
    unfold Stroke.curve
    fun_prop
  have w : Tendsto (fun p : Space X => (u.curve p.1,p.2)) (𝓝 (0,x)) (𝓝 (u.value,x)) := by
    simpa only [Stroke.at_zero] using c.tendsto
  exact w.eventually d.joint

theorem time : ∀ y z, H.dt u x y z = H.dt u x z y := by
  intro y z
  have c : Tendsto (fun t => (u.clock t,x)) (𝓝 0) (𝓝 (u.value,x)) := by
    simpa using ((u.time_rate 0).continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x:=x)))
  have a := rate ((smooth_product d.regular).differentiableAt (by simp))
  exact ((evald (evald a y) z).congr_of_eventuallyEq
    ((c.eventually d.joint).mono fun _ h => h z y)).unique (evald (evald a z) y)

theorem positive_base : Positive (H.back u x).val := by
  rw [back_val]
  exact block_pos d.positive

theorem valid (s : h.Sym) (k : Positive (H.back u x + h).val) : (H.input u x).Valid h := by
  have g : H.Sound u.still.value x := d
  have a := (background (u:=u.still) g)
  have f : (H.lock u x).Metric (H.back u x).val.inverse := by
    rw [←lock_val]
    exact (positive_base (u:=u.still) g).metric a
  exact ⟨d.positive_base.metric d.background,f,s,k.metric (d.background.add s),
    symmetric_shift d.regular,d.time⟩
end Sound

end Sheet

end Ricci5.Pencil
