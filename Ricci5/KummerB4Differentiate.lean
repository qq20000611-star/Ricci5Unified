import Ricci5.KummerB4Material

/-! # Differentiation under the slice integral with moving test and density -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {J U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E]
open MeasureTheory
variable {μ : Measure U} {r : J → ℝ → J}
  {Q Q' : J → U → Dual E} {f f' : J → U → E}

variable [IsFiniteMeasure μ]

theorem Vary.pair (a : Vary μ r Q Q') (b : Vary μ r f f') (j : J) :
    HasDerivAt (fun t => pairing μ Q f (r j t))
      (pairing μ Q' f j + pairing μ Q f' j) 0 := by
  let A := component Q' f
  let B := component Q f'
  let F := component Q f
  have k : Along μ r A := a.tangent.scalar b.base
  have l : Along μ r B := a.base.scalar b.tangent
  have h : Along μ r F := a.base.scalar b.base
  obtain ⟨C,hC,v⟩ := k.bound j
  obtain ⟨D,hD,w⟩ := l.bound j
  obtain ⟨s,hs,e⟩ := eventually_iff_exists_mem.mp
    (((v.and w).and (a.derivative j)).and (b.derivative j))
  have q := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun t => F (r j t)) (F':=fun t x => A (r j t) x+B (r j t) x)
    (bound:=fun _ => C+D) hs (Eventually.of_forall fun _ => h.meas _)
    (h.integrable a.origin _) ((k.meas _).add (l.meas _))
    (Eventually.of_forall fun x t ht => (norm_add_le _ _).trans
      (add_le_add ((e t ht).1.1.1 x) ((e t ht).1.1.2 x))) (integrable_const _)
    (Eventually.of_forall fun x t ht => ((e t ht).1.2 x).clm_apply ((e t ht).2 x))
  have t := q.2
  rw [a.origin,integral_add (k.integrable a.origin j) (l.integrable a.origin j)] at t
  exact t

theorem Vary.zero (a : Vary μ r Q Q') (b : Vary μ r f f')
    (v : ∀ j, pairing μ Q f j = 0) (j : J) :
    pairing μ Q' f j + pairing μ Q f' j = 0 :=
  (a.pair b j).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => v _))
end Testing

end Ricci5.Kummer.Residual
