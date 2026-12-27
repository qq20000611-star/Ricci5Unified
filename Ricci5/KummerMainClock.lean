import Ricci5.KummerMainSetup

/-! # Physical time as the primitive of the squared normalized length -/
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

structure Clock (s : Setup) (D : ℝ → ℝ) : Prop where
  cont : ContinuousOn D (Icc s.b s.p.T)
  positive : ∀ t ∈ Icc s.b s.p.T, 0 < D t

namespace Clock
variable {D : ℝ → ℝ} {x y t : ℝ}
def speed (s : Setup) (D : ℝ → ℝ) (t : ℝ) := D (projIcc _ _ s.time.le t) ^ 2
def time (s : Setup) (D : ℝ → ℝ) (t : ℝ) := ∫ v in s.b..t, speed s D v

theorem on_slab (D : ℝ → ℝ) (e : t ∈ Icc s.b s.p.T) : speed s D t = D t ^ 2 := by
  rw [speed,projIcc_of_mem s.time.le e]

theorem regular (d : s.Clock D) : Continuous (speed s D) :=
  (d.cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun _ => (projIcc _ _ s.time.le _).property)).pow 2

theorem pos (d : s.Clock D) (t : ℝ) : 0 < speed s D t :=
  sq_pos_of_pos (d.positive _ (projIcc _ _ s.time.le t).property)

theorem range (d : s.Clock D) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ t, speed s D t ∈ Icc m M := by
  have c : ContinuousOn (fun t => D t^2) (Icc s.b s.p.T) := d.cont.pow _
  obtain ⟨a,w,k⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr s.time.le) c
  obtain ⟨b,j,i⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s.time.le) c
  exact ⟨_,_,sq_pos_of_pos (d.positive a w),sq_pos_of_pos (d.positive b j),
    fun t => ⟨k (projIcc _ _ s.time.le t).property,i (projIcc _ _ s.time.le t).property⟩⟩

theorem derivative (d : s.Clock D) (t : ℝ) : HasDerivAt (time s D) (speed s D t) t :=
  intervalIntegral.integral_hasDerivAt_right (d.regular.intervalIntegrable _ _)
    (d.regular.stronglyMeasurableAtFilter _ _) d.regular.continuousAt

theorem base (s : Setup) (D : ℝ → ℝ) : time s D s.b = 0 := by simp [time]

theorem sandwich (d : s.Clock D) {m M : ℝ} (w : ∀ t, speed s D t ∈ Icc m M) (e : x ≤ y) :
    time s D y - time s D x ∈ Icc ((y-x)*m) ((y-x)*M) := by
  unfold time
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (d.regular.intervalIntegrable s.b x) (d.regular.intervalIntegrable x y),add_sub_cancel_left]
  constructor
  · simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ:=volume) e (continuous_const.intervalIntegrable _ _)
        (d.regular.intervalIntegrable _ _) (fun t _ => (w t).1)
  · simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ:=volume) e (d.regular.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _ => (w t).2)
end Clock

end Setup

end Ricci5.Kummer.Main
