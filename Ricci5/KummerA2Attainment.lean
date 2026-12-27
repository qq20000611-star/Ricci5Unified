import Ricci5.KummerA2Cover
import Ricci5.KummerA2Joint

/-! # A periodic continuous function attains its maximum on the lifted slab -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Periodic (L : Cover) (T : ℝ) (F : Field) :=
  ∀ v ∈ L.Λ, ∀ z ∈ slab T, F (z.1,z.2+v) = F z

variable {T ε : ℝ} {L : Cover} {F G : Field}

theorem Periodic.sub (h : Periodic L T F) (j : Periodic L T G) : Periodic L T (F-G) :=
  fun v p z t => by rw [Pi.sub_apply,Pi.sub_apply,h v p z t,j v p z t]
theorem Periodic.add (h : Periodic L T F) (j : Periodic L T G) : Periodic L T (F+G) :=
  fun v p z t => by rw [Pi.add_apply,Pi.add_apply,h v p z t,j v p z t]

theorem Periodic.maximum (h : Periodic L T F) (e : 0 ≤ T) (c : ContinuousOn F (slab T)) :
    ∃ z ∈ slab T, ∀ y ∈ slab T, F y ≤ F z := by
  let D := Icc 0 T ×ˢ Metric.closedBall (0:E) L.R
  have g : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have q : D.Nonempty := ⟨(0,0),⟨le_rfl,e⟩,Metric.mem_closedBall_self L.radius.pos.le⟩
  obtain ⟨z,t,w⟩ := g.exists_isMaxOn q (c.mono (fun _ x => x.1))
  refine ⟨z,t.1,fun y p => ?_⟩
  obtain ⟨v,u,m⟩ := L.bounded y.2
  rw [←h (-v) (L.Λ.neg_mem u) y p]
  exact w (show (y.1,y.2+ -v) ∈ D from ⟨p,by simpa [Metric.mem_closedBall,sub_eq_add_neg] using m⟩)

def tilted (F : Field) (ε : ℝ) (z : Y) := F z - ε*z.1

theorem Periodic.tilt (h : Periodic L T F) (ε : ℝ) : Periodic L T (tilted F ε) :=
  fun v g z e => by simp only [tilted,h v g z e]

theorem tilted_cont (c : ContinuousOn F (slab T)) (ε : ℝ) :
    ContinuousOn (tilted F ε) (slab T) :=
  c.sub (continuous_const.mul continuous_fst).continuousOn

end Ricci5.Kummer.AxisHeat
