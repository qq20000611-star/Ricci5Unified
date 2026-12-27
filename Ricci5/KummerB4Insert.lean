import Ricci5.KummerB4Background
import Ricci5.KummerB4LichAdd

/-! # Exact value after inserting an arbitrary split correction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

namespace Base
variable (a : Frame (Space X) ι) (x y : Space X) (p : Base X)

theorem action_add (v u : ChangeField X) :
    action a x y p (v+u) = action a x y p v + action a x y p u := by
  simp only [action,Prod.fst_add,Prod.snd_add,material,Shift.evolution_add,
    Shift.split_add,lie,Jet.add_d,Jet.add_val,add_apply]
  rw [lich_add]
  ring

def evaluate (g : Jet (Space X)) (r : Sharp (Space X)) (dt : Form (Space X)) :=
  p.shift.operator a p.speed p.metric p.sharp g r dt p.drift.1 p.drift.2.1 p.drift.2.2.1
    p.drift.2.2.2.1 p.drift.2.2.2.2 x y

def baseline := evaluate a x y p p.metric p.sharp

def value (t : Form (Space X)) (v : ChangeField X) (r : Sharp (Space X)) :=
  evaluate a x y p (p.metric+v.1) r (t+v.2)

def second (a : Frame (Space X) ι) (x y : Space X) (p : Base X)
    (h : Jet (Space X)) (r : Sharp (Space X)) :=
  higher a x y (p.coeff h r) (p.shift.split h)

structure Valid (p : Base X) : Prop where
  shear : p.shift.Sym
  metric : p.metric.Metric p.sharp

theorem insertion (e : p.Valid) (t : Form (Space X)) (v : ChangeField X)
    {r : Sharp (Space X)} (s : v.1.Sym) (m : (p.metric+v.1).Metric r) :
    value a x y p t v r =
    baseline a x y p t + action a x y p v + second a x y p v.1 r := by
  have u := p.shift.split_metric e.shear m
  rw [Shift.split_add] at u
  rw [value,evaluate,Shift.operator,Shift.split_add,Shift.evolution_add,
    spatialError_eq _ _ _ _ _ _ _ _ (p.shift.split_metric e.shear e.metric)
      (p.shift.split_sym e.shear s) u]
  simp only [baseline,evaluate,Shift.operator,modified_self,second,higher,coeff,
    Jet.add_val,Shift.split_val,action,material,lie,Jet.add_d,add_apply]
  ring

end Base

end Ricci5.Kummer.Residual
