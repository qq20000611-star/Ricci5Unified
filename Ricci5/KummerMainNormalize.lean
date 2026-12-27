import Ricci5.KummerMainClock

/-! # Order isomorphism and inverse derivative for the full lifetime -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

namespace Clock
variable {D : ℝ → ℝ} {x y t z : ℝ}

theorem strict (d : s.Clock D) : StrictMono (time s D) := by
  obtain ⟨m,M,h,_,k⟩ := d.range
  intro x y i
  exact sub_pos.mp ((mul_pos (sub_pos.mpr i) h).trans_le (d.sandwich k i.le).1)

theorem onto (d : s.Clock D) : Function.Surjective (time s D) := by
  obtain ⟨m,M,h,_,k⟩ := d.range
  have c : Continuous (time s D) := continuous_iff_continuousAt.mpr fun u =>
    (d.derivative u).continuousAt
  intro y
  let r := |y|/m
  have r0 : 0 ≤ r := by unfold r; positivity
  have e : r*m = |y| := div_mul_cancel₀ _ h.ne'
  have j := (d.sandwich k (sub_le_self s.b r0)).1
  have i := (d.sandwich k (le_add_of_nonneg_right (a:=s.b) r0)).1
  rw [base,sub_sub_cancel,e] at j
  rw [base,add_sub_cancel_left,e] at i
  obtain ⟨u,_,a⟩ := intermediate_value_Icc (show s.b-r ≤ s.b+r by linarith)
    c.continuousOn (show y ∈ _ from ⟨by linarith [neg_le_abs y],by linarith [le_abs_self y]⟩)
  exact ⟨u,a⟩

def normal (d : s.Clock D) := StrictMono.orderIsoOfSurjective (time s D) d.strict d.onto
def τ (d : s.Clock D) := d.normal.symm
def stop (d : s.Clock D) := d.normal s.p.T

theorem start_eq (d : s.Clock D) : d.normal s.b = 0 := base _ _
theorem positive_stop (d : s.Clock D) : 0 < d.stop :=
  d.start_eq ▸ d.normal.strictMono s.time
theorem left (d : s.Clock D) : d.τ 0 = s.b := by
  rw [← d.start_eq]
  exact d.normal.symm_apply_apply _
theorem right (d : s.Clock D) : d.τ d.stop = s.p.T := d.normal.symm_apply_apply _
theorem inside (d : s.Clock D) (e : t ∈ Ico 0 d.stop) : d.τ t ∈ Ico s.b s.p.T := by
  exact ⟨d.left ▸ d.τ.monotone e.1, d.right ▸ d.τ.strictMono e.2⟩
theorem event (d : s.Clock D) : Tendsto d.τ (𝓝[<] d.stop) (𝓝[<] s.p.T) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [d.right] using (d.τ.continuous.tendsto d.stop).mono_left
      (nhdsWithin_le_nhds (s:=Iio d.stop))
  · filter_upwards [self_mem_nhdsWithin] with t m
    exact d.right ▸ d.τ.strictMono (show t < d.stop from m)

theorem inverse_deriv (d : s.Clock D) (e : t ∈ Icc 0 d.stop) :
    HasDerivAt d.τ (D (d.τ t)^2)⁻¹ t := by
  have w : d.τ t ∈ Icc s.b s.p.T :=
    ⟨d.left ▸ d.τ.monotone e.1, d.right ▸ d.τ.monotone e.2⟩
  rw [← on_slab D w]
  exact HasDerivAt.of_local_left_inverse d.τ.continuous.continuousAt
    (d.derivative _) (d.pos _).ne' (Eventually.of_forall d.normal.apply_symm_apply)

end Clock

end Setup

end Ricci5.Kummer.Main
