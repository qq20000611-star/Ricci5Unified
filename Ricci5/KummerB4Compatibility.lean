import Ricci5.KummerB4Transport

/-! # Frame changes preserve the metric identities -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {g h : Jet V} {b : Sharp V}

theorem Jet.Sym.act (s : g.Sym) (l : LinearJet V)
    (d : ∀ i j, l.C i j = l.C j i) : (l.act g).Sym := by
  constructor
  · intro x y; exact s.base _ _
  · intro x y z
    simp only [LinearJet.act_d,s.base,s.first]; ring
  · intro t x y z
    simp only [LinearJet.act_dd,s.base,s.first,s.second]; ring
  · intro t x
    apply ContinuousLinearMap.ext; intro y
    apply ContinuousLinearMap.ext; intro z
    simp only [LinearJet.act_dd,s.commute,d]; ring

omit [FiniteDimensional ℝ V] in
theorem Change.Pulls.sym {c : Change V} (e : c.Pulls g h) (s : g.Sym) : h.Sym := by
  constructor
  · intro x y; rw [e.base,e.base,s.base]
  · intro x y z
    simp only [e.first,s.base,s.first]; ring
  · intro t x y z
    simp only [e.second,s.base,s.first,s.second]; ring
  · intro t x
    apply ContinuousLinearMap.ext; intro y
    apply ContinuousLinearMap.ext; intro z
    simp only [e.second,s.commute,c.sym,c.sym₁]; ring

/-- Inverse by congruence, with the change going from new to old coordinates. -/
def dualMove (J : V ≃L[ℝ] V) (b : Sharp V) : Sharp V :=
  bundle (fun f => J.symm (b (f.comp J.symm.toContinuousLinearMap)))
    (by intro x y; simp [ContinuousLinearMap.add_comp])
    (by intro r x; simp [ContinuousLinearMap.smul_comp])

theorem dualMove_apply (J : V ≃L[ℝ] V) (b : Sharp V) (f : Dual V) :
    dualMove J b f = J.symm (b (f.comp J.symm.toContinuousLinearMap)) := rfl

theorem Jet.Metric.move (s : g.Metric b) (u : h.Sym) (J : V ≃L[ℝ] V)
    (e : ∀ x y, h.val x y = g.val (J x) (J y)) : h.Metric (dualMove J b) := by
  refine ⟨u,fun x hx => ?_,fun f => ?_,fun x => ?_⟩
  · rw [e]; exact s.positive _ (by simpa using hx)
  · apply ContinuousLinearMap.ext; intro x
    simp [e,dualMove_apply,s.right]
  · have a : (h.val x).comp J.symm.toContinuousLinearMap = g.val (J x) := by
      apply ContinuousLinearMap.ext; intro y
      simp [e]
    rw [dualMove_apply,a,s.left,J.symm_apply_apply]

theorem Change.Pulls.metric {c : Change V} (e : c.Pulls g h)
    (m : g.Metric b) : h.Metric (dualMove c.J b) :=
  m.move (e.sym m.toSym) _ e.base

end Ricci5.Kummer.Residual
