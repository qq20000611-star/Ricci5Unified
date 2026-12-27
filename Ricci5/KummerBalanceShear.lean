import Ricci5.KummerBalanceMove

/-! # Nilpotent change of the axial basis including time and diffusion slots -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g f : Jet (Space X)} {b d : Sharp (Space X)} {dt : Form (Space X)} {A : Square}
  {a : Frame (Space X) Ix} {B M H : Ix → Ix → HeatJet.Jet A}
  {β : Shift X} {τ c : X} {dc : Lin (Space X) X} {u : Space X} {du : Lin (Space X) (Space X)}
  {i j k : Ix}

def shift (β : Shift X) (τ : X) : Data (Space X) X := ⟨β.β,β.d,β.dd,τ⟩
def rateShift (τ : X) : Lin (Space X) (Space X) := q.smulRight (up τ)
def side (a : Frame (Space X) Ix) (j : Ix) := (a.l j).comp up

structure Axial (a : Frame (Space X) Ix) : Prop where
  basis : IsBasis a
  axis : a.l 0 = q

def entry (i j : Ix) {R : Type*} [Zero R] [One R] : R := if i=j then 1 else 0

variable (s : Axial a)
include s
theorem mode (A : Square) (b : Sharp (Space X)) (β : Shift X) (τ : X) (i j : Ix) :
    Data.map a A b β.raw (rateShift τ) i j =
      entry i j + if i=0 then (shift β τ).take a A b (side a j) else 0 := by
  have h : q (a.e i) = if i=0 then 1 else 0 := by
    simp only [←s.axis,s.basis 0 i,eq_comm (a:=0) (b:=i)]
  have v : rateShift τ (a.e i) = q (a.e i) • up τ := rfl
  simp only [Data.map,Data.take,Data.line,shift,entry,side,ContinuousLinearMap.flip_apply,
      Shift.raw_A,Shift.raw_B,Shift.raw_C,shear_apply,v,h,map_add,s.basis j i,eq_comm (a:=j) (b:=i)]
  split_ifs <;> apply HeatJet.Jet.ext <;> simp [Pi.zero_def]

end Ricci5.Balance
