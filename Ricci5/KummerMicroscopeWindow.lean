import Ricci5.KummerMicroscopeWide

/-! # Uniform collapse of the whole square-root transition on the observing window -/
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

open Tracking (Track)
namespace Wide
variable (g : Wide l a σ δ T z)
include g

theorem slow : Tendsto (fun n => 2 * L.price (1/2) 1 (A n).l) l (𝓝 0) := by
  simpa only [mul_zero,Function.comp_apply] using
    (((L.price_zero (d:=1/2) (by norm_num) 1).comp g.small).const_mul 2)

theorem collapse :
    Tendsto (fun y : I × Y => Mark.scale (actual (a y.1) (σ y.1) (δ y.1) y.2) / δ y.1^2)
      (joint l T z) (𝓝 0) := by
  obtain ⟨C,k,D,d,e⟩ := g.local_box
  have u := g.tiny.const_mul 8
  have v := (g.slow.mul_const (3*C)).pow 2
  rw [mul_zero] at u
  rw [zero_mul,zero_pow (by norm_num : 2 ≠ 0)] at v
  have f := u.max v
  rw [max_self] at f
  refine squeeze_zero' ?_ ?_ (f.comp joint_fst)
  · filter_upwards with y using div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  filter_upwards [joint_fst.eventually e,joint_snd.eventually d] with y j b
  obtain ⟨r,w⟩ := j.2 _ b
  let n := y.1
  let X := sample (a n) (σ n) (δ n) y.2 r
  have m : Close (a n).pin X.pin (C*δ n) := w
  change X.mass / δ n^2 ≤ max _ _
  rcases le_total (2*(C*δ n)) (a n).extent with l₁|l₁
  · apply le_max_of_le_left
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((a n).nearby X m l₁).2 (sq_nonneg _)
  apply le_max_of_le_right
  have x := (a n).stretch X m
  have h : Real.sqrt X.mass / X.extent ≤ 2 * L.price (1/2) 1 (A n).l := X.root_bound
  have t : 0 < δ n := j.1
  have p₁ := (div_le_iff₀ X.long).mp h
  have p₂ := mul_le_mul_of_nonneg_left (show X.extent ≤ 3*C*δ n by linarith)
    ((div_nonneg (Real.sqrt_nonneg _) X.long.le).trans h)
  have z := pow_le_pow_left₀ (Real.sqrt_nonneg _) (p₁.trans p₂) 2
  rw [Real.sq_sqrt X.positive.le] at z
  rw [div_le_iff₀ (sq_pos_of_pos t)]
  exact z.trans_eq (by ring)

theorem order :
    ∀ᶠ y in joint l T z, atTime (σ y.1) (δ y.1) y.2 ∈ Icc 0 (A y.1).T ∧
      ∀ e : atTime (σ y.1) (δ y.1) y.2 ∈ Icc 0 (A y.1).T,
       let b := sample (a y.1) (σ y.1) (δ y.1) y.2 e
       b.mass ≤ b.extent ∧ b.mass ≤ δ y.1 := by
  filter_upwards [g.lands,joint_fst.eventually g.pos,
    joint_fst.eventually (g.slow.eventually (ge_mem_nhds zero_lt_one)),
    g.collapse.eventually (ge_mem_nhds zero_lt_one)] with y m u v w
  refine ⟨m,fun e => ?_⟩
  let b := sample (a y.1) (σ y.1) (δ y.1) y.2 e
  have h : b.mass ≤ δ y.1^2 := (div_le_one (sq_pos_of_pos u)).mp w
  exact ⟨b.mass_root.trans ((div_le_one b.long).mp (b.root_bound.trans v)),
    b.mass_root.trans (Real.sqrt_le_iff.mpr ⟨u.le,h⟩)⟩

end Wide

end Ricci5.Microscope
