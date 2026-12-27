import Ricci5.KummerPencilBilinear

/-! # The exact nonlinear tensor to place on the right of the frozen equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

abbrev Input (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Jet (Space X) × Jet (Space X) × Shift X × Form (Space X) × X × X × Lin (Space X) X

def Sheet.input (H : Sheet X) (u : Stroke) (x : X) : Input X :=
  (H.back u x,H.lock u x,H.shear u x,H.dt u x,H.twist u x,H.advect u x,H.slope u x)

namespace Input
variable (G : Input X)
def base := G.1
def fixed := G.2.1
def shift := G.2.2.1
def dt := G.2.2.2.1
def twist := G.2.2.2.2.1
def motion := G.2.2.2.2.2.1
def slope := G.2.2.2.2.2.2
def ref := G.base.val.inverse
def inv (h : Jet (Space X)) := (G.base+h).val.inverse

structure Valid (h : Jet (Space X)) : Prop where
  metric : G.base.Metric G.ref
  frozen : G.fixed.Metric G.ref
  sym : h.Sym
  total : (G.base+h).Metric (G.inv h)
  shear : G.shift.Sym
  time : ∀ x y, G.dt x y = G.dt y x

variable (a : Frame (Space X) ι) (h : Jet (Space X))

def flow :=
  Shift.evolutionForm (G.base+h) G.dt G.twist G.motion G.slope +
    modifiedForm a (G.shift.split G.base) G.ref (G.shift.split (G.base+h)) (G.inv h)

def source := -(lapForm a G.fixed G.ref h + G.flow a h)

theorem flow_eq (y z : Space X) : G.flow a h y z =
    G.shift.operator a 1 G.base G.ref (G.base+h) (G.inv h) G.dt G.twist G.motion G.slope
      0 0 y z := by
  change Shift.evolution _ _ _ _ _ _ _ + modified _ _ _ _ _ _ _ = _
  rw [Shift.operator,one_mul,lie]
  simp [Shift.insert_apply]

theorem source_eq (y z : Space X) : G.source a h y z =
    -(lich a G.fixed G.ref h y z + G.flow a h y z) := rfl

end Input

end Ricci5.Pencil
