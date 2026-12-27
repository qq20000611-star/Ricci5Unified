import Ricci5.KummerA5Access
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Boundedness of the forward inverse by the closed graph theorem -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern}

/-- The heat operator only sees values on the closed strip. -/
def rightInverse (v : Y p b) : X p b := v.datum.solves.regular.pack

theorem inverse_solves (v : Y p b) : Solves p b v.src (rightInverse v).raw :=
  v.datum.solves.congr (rightInverse v).regular v.datum.solves.regular.read (fun _ _ => rfl)

theorem eq_inverse {v : Y p b} {u : X p b} (i : Initial p b u.raw)
    (e : EqOn (heat p u.raw) v.src p.strip) : u = rightInverse v :=
  X.ext ((Solves.mk u.regular i e).unique (inverse_solves v) (fun _ _ => rfl))

def linearHeat (p : Params) (b : Pattern) : Y p b →ₗ[ℝ] X p b where
  toFun := rightInverse
  map_add' v w := by
    symm
    apply eq_inverse ((inverse_solves v).initial.add (inverse_solves w).initial)
    intro u h
    rw [Space.raw_add,heat_add,Pi.add_apply,(inverse_solves v).pde h,(inverse_solves w).pde h]
    rfl
  map_smul' c v := by
    symm
    apply eq_inverse ((inverse_solves v).initial.smul c)
    intro u h
    change heat p (c • (rightInverse v).raw) u = _
    rw [heat_smul,Pi.smul_apply,(inverse_solves v).pde h]
    rfl

theorem modes_closed (p : Params) (b : Pattern) : IsClosed (modes p b : Set (ℝ → ℝ)) := by
  unfold modes
  exact Submodule.closed_of_finiteDimensional _

theorem initial_closed {u : ℕ → X p b} {v : X p b} (a : Tendsto u atTop (𝓝 v))
    (d : ∀ n, Initial p b (u n).raw) : Initial p b v.raw := by
  have l : Tendsto (fun n x => (u n).raw .v (p.t₀,x)) atTop
      (𝓝 (fun x => v.raw .v (p.t₀,x))) := tendsto_pi_nhds.mpr
    (fun x => Space.pointwise a .v (p.t₀,x))
  exact (modes_closed p b).mem_of_tendsto l (Eventually.of_forall d)

theorem heat_graph (u : ℕ → Y p b) (f : Y p b) (e : X p b)
    (h : Tendsto u atTop (𝓝 f)) (l : Tendsto (linearHeat p b ∘ u) atTop (𝓝 e)) :
    e = linearHeat p b f := by
  apply eq_inverse (initial_closed l (fun n => (inverse_solves (u n)).initial))
  intro x m
  have a := Space.pointwise l
  apply tendsto_nhds_unique ((a .t x).sub ((a .zz x).const_mul p.a))
  exact (Space.pointwise h () x).congr' (Eventually.of_forall fun n =>
    ((inverse_solves (u n)).pde m).symm)

/-- The single-event solver for .one and the even solver for .pair. -/
def J (p : Params) (b : Pattern) : Y p b →L[ℝ] X p b :=
  ContinuousLinearMap.ofSeqClosedGraph (g:=linearHeat p b) heat_graph

theorem J_solves (v : Y p b) : Solves p b v.src (J p b v).raw := inverse_solves v

theorem J_iff (v : Y p b) (u : X p b) : u = J p b v ↔
    Initial p b u.raw ∧ EqOn (heat p u.raw) v.src p.strip := by
  constructor
  · rintro rfl; exact ⟨(J_solves v).initial,(J_solves v).pde⟩
  exact fun h => eq_inverse h.1 h.2

theorem J_bound (v : Y p b) : ‖J p b v‖ ≤ ‖J p b‖ * ‖v‖ := (J p b).le_opNorm v

end Ricci5.Kummer.Terminal
