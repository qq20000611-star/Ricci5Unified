import Ricci5.KummerMainGraph

/-! # Continuity of the terminal inverse for convergence strictly before the last time -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Limits
variable {p : Params} {b : Pattern} {ι : Type*} {L : Filter ι} {M : ℝ}

theorem inverse {f : ι → Y p b} {g : Y p b} (m : ∀ᶠ n in L, ‖f n‖ ≤ M)
    (t : ∀ u ∈ p.strip, u.1 < p.T → Tendsto (fun n => (f n).src u) L (𝓝 (g.src u))) :
    Tendsto (fun n => (J p b (f n)).raw) L (𝓝 (J p b g).raw) := by
  have q := m.mono fun n k => (J_bound (f n)).trans
    (mul_le_mul_of_nonneg_left k (norm_nonneg _))
  apply criterion (Setup.compact_cube (‖J p b‖*M)) (q.mono fun _ e => cube_mem _ e)
  intro K k hn U v
  obtain ⟨w,rfl,_⟩ := recover v (q.filter_mono k)
  have i : Initial p b w.raw := initial v (Eventually.of_forall fun n => (J_solves (f n)).initial)
  have h : EqOn (heat p w.raw) g.src p.strip := by
    have c := w.global.cont (norm_nonneg _) w.deriv
    apply from_open ((c .t).sub (continuousOn_const.mul (c .zz)))
      (g.global.osc.cont p.holder.pos)
    intro u hu r
    exact tendsto_nhds_unique_of_eventuallyEq
      ((point v .t u).sub ((point v .zz u).const_mul p.a)) ((t u hu r).mono_left k)
      (Eventually.of_forall fun n => (J_solves (f n)).pde hu)
  rw [(J_iff g w).mpr ⟨i,h⟩]

theorem inverse_continuous {A : Type*} [TopologicalSpace A] (f : A → Y p b)
    (m : ∀ x, ‖f x‖ ≤ M)
    (t : ∀ u ∈ p.strip, u.1 < p.T → Continuous (fun x => (f x).src u)) :
    Continuous (fun x => (J p b (f x)).raw) :=
  continuous_iff_continuousAt.mpr fun x =>
    inverse (Eventually.of_forall m) fun u i d => (t u i d).tendsto x

end Limits

end Ricci5.Kummer.Main
