import Ricci5.KummerCoframeFirst

/-! # Koszul identity with the commutator of the spatial frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

def lower (F : V → V) (R : V → Lin V V) (g : V → Form V) (p x y z : V) :=
  g (F p) (fderiv ℝ (lift F R) p (R p x) y) (lift F R p z)

def variation (F : V → V) (R : V → Lin V V) (g h : V → Form V) (p x y z : V) :=
  fderiv ℝ h p (R p x) y z -
  fderiv ℝ g (F p) (lift F R p x) (lift F R p y) (lift F R p z)

def twist (F : V → V) (R : V → Lin V V) (g : V → Form V) (p x y z : V) :=
  g (F p) (fderiv ℝ F p (bracket R p x y)) (lift F R p z)

namespace Basic
variable (b : Basic F R g h p)
include b

theorem sum (x y z : V) :
    variation F R g h p x y z = lower F R g p x y z + lower F R g p x z y := by
  unfold variation lower
  rw [b.first,b.sym.self_of_nhds (lift F R p y)]
  change _ + _ + _ - fderiv ℝ g (F p) (fderiv ℝ F p (R p x)) _ _ = _
  abel

theorem diff (x y z : V) :
    twist F R g p x y z = lower F R g p x y z - lower F R g p y x z := by
  rw [twist,← b.skew,map_sub,sub_apply]
  rfl

theorem koszul (x y z : V) : lower F R g p x y z =
    (variation F R g h p x y z + variation F R g h p y x z - variation F R g h p z x y +
      twist F R g p x y z - twist F R g p x z y - twist F R g p y z x)/2 := by
  simp only [b.sum,b.diff]
  ring

end Basic

end Ricci5.Coframe
