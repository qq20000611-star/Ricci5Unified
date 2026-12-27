import Ricci5.KummerMicroscopeWindow

/-! # Joint zero limit and uniform Hölder modulus of unnormalized period inputs -/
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

theorem zero (j : Fin 3) :
    Tendsto (fun y : I × Y => reduced (a y.1) (σ y.1) (δ y.1) y.2 j)
      (joint l T z) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ g.collapse
  filter_upwards [g.lands] with y m
  let b := sample (a y.1) (σ y.1) (δ y.1) y.2 m
  change ‖((δ y.1^2)⁻¹ • b.spin) j‖ ≤ b.mass / δ y.1^2
  rw [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr
    (sq_nonneg (δ y.1))),←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((b.component j).trans
    (by nlinarith [b.small,b.positive])) (sq_nonneg _)

theorem track :
    Track l T L.p.α (fun n => reduced (a n) (σ n) (δ n)) z 0 := by
  apply Tracking.pi
  intro j
  obtain ⟨U,u,D,q,e⟩ := Filter.mem_prod_iff.mp g.order
  refine ⟨g.zero j,D,q,32*2^L.p.α,by positivity,?_⟩
  filter_upwards [u,g.pos] with n t k
  intro x v y w h p m
  obtain ⟨u₁,u₂⟩ := @e (n,x) ⟨t,v⟩
  obtain ⟨v₁,v₂⟩ := @e (n,y) ⟨t,w⟩
  let b := sample (a n) (σ n) (δ n) x u₁
  let c := sample (a n) (σ n) (δ n) y v₁
  have l : distP b.pin c.pin ≤ δ n*(2*h) := (pair (a n) (σ n) k m).trans_eq (by ring)
  have b₀ := u₂ u₁
  have c₀ := v₂ v₁
  change dist ((((δ n)^2)⁻¹ • c.spin) j) ((((δ n)^2)⁻¹ • b.spin) j) ≤ _
  rw [Real.dist_eq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos k)),inv_mul_le_iff₀ (sq_pos_of_pos k)]
  have f : |c.spin j-b.spin j| ≤ 32*δ n^2*(2*h)^L.p.α := by
    rcases le_total c.pin.1 b.pin.1 with a|a
    · exact b.far_past c a (by positivity) k b₀.1 c₀.1 b₀.2 c₀.2 l j
    rw [abs_sub_comm]
    exact c.far_past b a (by positivity) k c₀.1 b₀.1 c₀.2 b₀.2
      ((distP_comm _ _).trans_le l) j
  rw [Real.mul_rpow (by norm_num) p.le] at f
  exact f.trans_eq (by ring)

end Wide

end Ricci5.Microscope
