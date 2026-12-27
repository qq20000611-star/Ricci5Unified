import Ricci5.KummerAgesInterval

/-! # Interior time coordinates stay strictly inside the original time interval -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ages

open Kummer.AxisHeat Cylinder Upgrade
open Microscope (atTime)
open Survey (origin)
variable {p : Ultrafilter ℕ} {D τ σ δ : ℕ → ℝ} {b : Bool} {T t r : ℝ} {z y : Y}

namespace Interval
variable (a : Interval p D τ σ δ b T t)
include a

theorem positive (s : ℝ) (m : b = true → 0 < s) :
    ∀ᶠ i in p, 0 < σ i + δ i^2 * s := by
  have v := a.back
  split at v
  next h =>
    rw [v]
    filter_upwards [a.pos] with i k
    simpa using mul_pos (sq_pos_of_pos k) (m h)
  filter_upwards [a.pos,v.eventually (eventually_gt_atTop (-s))] with i k h
  rw [lt_div_iff₀ (sq_pos_of_pos k)] at h
  linarith

theorem active (g : z.1 < T) (m : b = true → 0 < z.1) :
    ∀ᶠ i in p, atTime (σ i) (δ i) z ∈ Ioo 0 (D i) :=
  (a.positive _ m).and (a.look _ g)

theorem factor {u : ℝ} (e : Tendsto (fun y : ℕ × Y => y.2.1)
    (joint p 1 z) (𝓝 u)) (l : u < T) :
    ∀ᶠ y in joint p 1 z, atTime (σ y.1) (δ y.1) y.2 ≤ D y.1 := by
  obtain ⟨s,m,n⟩ := exists_between l
  filter_upwards [joint_fst.eventually (a.look s n),e.eventually (ge_mem_nhds m)] with y k v
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left v (sq_nonneg _)) _) k.le

theorem begins (h : b = true) : σ = 0 := by simpa [h] using a.back

theorem above (h : b = true) : 0 < T := (a.start h).trans a.member

theorem edge (h : b = true) (x : E) :
    Optics.Timed p 1 D σ δ (0,x) := by
  refine ⟨a.pos,⟨le_rfl,zero_le_one⟩,?_⟩
  have e := a.factor (z:=(0,x)) (continuousAt_fst.tendsto.comp
    (joint_snd.mono_right nhdsWithin_le_nhds)) (a.above h)
  filter_upwards [e,joint_snd.eventually self_mem_nhdsWithin] with y v u
  refine ⟨?_,v⟩
  rw [a.begins h,atTime,Pi.zero_apply,zero_add]
  exact mul_nonneg (sq_nonneg _) u.1

end Interval

end Ricci5.Ages
