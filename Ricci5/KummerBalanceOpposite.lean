import Ricci5.KummerBalanceShear

/-! # Cancellation of the two axial shears in all heat jet slots -/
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

def Counter (a : Frame (Space X) Ix) (β : Shift X) (τ : X) (b : Sharp (Space X))
    {A : Square} (H : Ix → Ix → HeatJet.Jet A) :=
  ∀ i j, H i j = entry i j - if i=0 then (shift β τ).take a A b (side a j) else 0

open Matrix

theorem cancel_shear {R : Type*} [CommRing R] (M : Ix → R) (z : M 0 = 0) :
    (of fun i j => entry i j - (if i=0 then M j else 0)) *
    (of fun i j => entry i j + (if i=0 then M j else 0)) = (1 : Matrix Ix Ix R) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,sub_mul,mul_add,
    Finset.sum_add_distrib,entry,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,
    Matrix.one_apply]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,z]
  by_cases e : i = 0 <;> simp [e]

theorem Counter.cancel (s : Axial a) (e : Counter a β τ b H) :
    of H * of (Data.map a A b β.raw (rateShift τ)) = 1 := by
  rw [show H = _ from funext fun i => funext (e i),
    show Data.map a A b β.raw (rateShift τ) = _ from funext fun i => funext (mode s A b β τ i)]
  apply cancel_shear
  have u (x : X) : side a 0 x = 0 := by simp [side,s.axis]
  apply HeatJet.Jet.ext <;> simp [Data.take,u,Pi.zero_def]

end Ricci5.Balance
