import Ricci5.KummerA2Integrated
import Ricci5.KummerA2Hessian

/-! # The time derivative of the actual heat sum up to the two boundary faces -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {B a M T : ℝ} {F : Field} {u : Family}

theorem Coherent.low_deriv (v : Coherent u) (d : 0 < B)
    (n : ℕ) (w : Word) (x : E) (t : ℝ) :
    HasDerivAt (fun s => low B u n w (s,x)) (low B u n (none::w) (t,x)) t :=
  HasDerivAt.fun_sum (A:=fun i r => u (scale B i) w (r,x))
    (fun i _ => (v _ (scale_pos d i) w none).temporal x t)

theorem Coherent.low_cont (v : Coherent u) (d : 0 < B) (n : ℕ) (w : Word) (x : E) :
    Continuous (fun s => low B u n w (s,x)) :=
  continuous_iff_continuousAt.mpr fun t => (v.low_deriv d n w x t).continuousAt

def velocity (B : ℝ) (F : Field) : Field := F + trace₅ (potential B F)

namespace Rough
variable (f : Rough T a M F) (d : 0 < B) (g : T ≤ B^2)
include f d g

theorem integrated (x : E) {s : ℝ} (h : s ∈ Icc 0 T) :
    potential B F [] (s,x) = ∫ t in (0:ℝ)..s, velocity B F (t,x) := by
  let u := heatPart F
  have v := heat_coherent f.data
  refine integrate_limit
    (v:=fun n t => low B u n [] (t,x)) (d:=fun n t => low B u n dt (t,x))
    (C:=M + 5 * (geom a * B^a * (kernelCost*M)))
    h.1 (fun n => v.low_deriv d n [] x) ?_ (fun n => v.low_cont d n dt x)
    ?_ ?_ ((f.lowSum (w:=[]) d (by simp)).lim _)
  · intro n
    simp only [low,u,heatPart,piece_past (scale_pos d _) f.past [] (0,x) le_rfl,
      Finset.sum_const_zero]
  · intro n t j
    rw [show low B u n dt (t,x) = _ from
      low_time (z:=(t,x)) d f.data f.past n (j.2.trans (h.2.trans g))]
    exact (abs_add_le _ _).trans (add_le_add (approx_bound f.bound _ _) (f.trace_partial d n _))
  · intro t j
    have e : (t,x) ∈ slab T := ⟨j.1.le,j.2.trans h.2⟩
    have l := (P_lim d g e j.1 f.data f.past f.cont).add (f.trace_lim d (t,x))
    simpa only [P,trace₅,sub_add_cancel,velocity,Pi.add_apply,u] using! l

theorem temporal : Temporal (Icc 0 T) (potential B F []) (velocity B F) := by
  intro x t p
  have a : ContinuousOn (velocity B F) (slab T) :=
    f.cont.add (((f.trace_osc d).restrict (subset_univ _)).cont f.frac.pos)
  exact recover (g:=fun r => velocity B F (r,x))
    (a.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ j => j))
    (fun _ j => f.integrated d g x j) p
end Rough

end Ricci5.Kummer.AxisHeat
