import Ricci5.KummerB4Amplitude
import Ricci5.KummerB4Remainder

/-! # The linearized action in a time-dependent split chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

abbrev Drift (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X × X × Lin (Space X) X × Space X × Lin (Space X) (Space X)
abbrev Base (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Shift X × Jet (Space X) × Sharp (Space X) × ℝ × Drift X
abbrev ChangeField (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Jet (Space X) × Form (Space X)

variable (a : Frame (Space X) ι) (p : Base X)
namespace Base
def shift := p.1
def metric := p.2.1
def sharp := p.2.2.1
def speed := p.2.2.2.1
def drift := p.2.2.2.2

variable (h : Jet (Space X)) (dt : Form (Space X)) (x y : Space X)
def material (D : Drift X) (b : Shift X) :=
  Shift.evolution h dt D.1 D.2.1 D.2.2.1 x y -
    lie h D.2.2.2.1 (b.insert D.2.2.2.1 D.2.2.2.2) x y

def action (a : Frame (Space X) ι) (x y : Space X) (p : Base X) (v : ChangeField X) :=
  material v.1 v.2 x y p.drift p.shift -
    p.speed * lich a (p.shift.split p.metric) p.sharp (p.shift.split v.1) x y

def coeff (r : Sharp (Space X)) : Coeff (Space X) :=
  (p.shift.split p.metric, p.sharp, p.metric.val+h.val, r, p.speed)

theorem action_smul (v : ChangeField X) (s : ℝ) :
    action a x y p (s • v) = s * action a x y p v := by
  simp only [action,Prod.smul_fst,Prod.smul_snd,material,Shift.evolution_scale,
    Shift.amplitude,lich_scale,lie,Jet.smul_val,Jet.smul_d,smul_apply,smul_eq_mul]
  ring

end Base

end Ricci5.Kummer.Residual
