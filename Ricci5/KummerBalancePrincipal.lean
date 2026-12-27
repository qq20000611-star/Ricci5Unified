import Ricci5.KummerBalanceOpposite

/-! # Identification of the full elliptic symbol after the axial shear -/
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

omit [FiniteDimensional ℝ X] in
theorem Counter.value (s : Axial a) (e : Counter a β τ b H) (i j : Ix) :
    (H i j).v = a.l j (β.J (a.e i)) := by
  have h : q (a.e i) = if i=0 then 1 else 0 := by
    simp only [←s.axis,s.basis 0 i,eq_comm (a:=0) (b:=i)]
  rw [e]
  simp only [entry,Shift.J,transport_apply,map_sub,map_smul,smul_eq_mul,s.basis j i,
    eq_comm (a:=j) (b:=i),h]
  split_ifs <;> simp [sub_eq_add_neg,Data.take,shift,side]

theorem Counter.symbol (s : Axial a) (e : Counter a β τ (β.sharp b) H)
    (m : ∀ i j, (M i j).v = co a b i j)
    (n : ∀ i j, (HeatJet.push M H i j).v = A i j) : A = co a (β.sharp b) := by
  funext i j
  have u (i : Ix) : dualize a (fun k => (H k i).v) = (a.l i).comp β.J.toContinuousLinearMap := by
    simp_rw [e.value s]
    exact expand_dual a ((a.l i).comp β.J.toContinuousLinearMap)
  rw [←n,HeatJet.push,HeatJet.form_v]
  simp_rw [m]
  rw [form_co,raised,u,u]
  rfl

end Ricci5.Balance
