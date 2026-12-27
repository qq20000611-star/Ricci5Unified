import Ricci5.KummerB4HHScale
import Ricci5.KummerB4MixedScale
import Ricci5.KummerB4RicciForm

/-! # Reassembling block bounds into a tensor bound -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

omit [FiniteDimensional ℝ X] in
theorem from_blocks {F : Points I → Form (Space X)}
    (sym : ∀ i x y, F i x y = F i y x)
    (a : H d w (fun i => F i axis axis))
    (b : ∀ x, H d w (fun i => F i axis (up x)))
    (c : ∀ x y, H d w (fun i => F i (up x) (up y)))
    (x y : Space X) : H d w (fun i => F i x y) := by
  have p := (((a.times (q x*q y)).add ((b (v y)).times (q x))).add
    ((b (v x)).times (q y))).add (c (v x) (v y))
  refine p.congr fun i => ?_
  conv => rhs; rw [decompose x, decompose y]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,up_v]
  rw [sym i (vertical x) axis]
  ring

def Shift.evolutionForm (g : Jet (Space X)) (dt : Form (Space X)) (F c : X)
    (dc : Lin (Space X) X) : Form (Space X) :=
  slot2 x y => dt x y - g.d (up c) x y + g.val (transportRate F dc x) y +
    g.val x (transportRate F dc y)

theorem Shift.evolution_sym {g : Jet (Space X)} (s : g.Sym) {dt : Form (Space X)}
    (h : ∀ x y, dt x y = dt y x) (F c : X) (dc : Lin (Space X) X) (x y : Space X) :
    evolution g dt F c dc x y = evolution g dt F c dc y x := by
  simp only [evolution,h,s.first,s.base]
  ring

end Ricci5.Kummer.Residual
