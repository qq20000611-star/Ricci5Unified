import Ricci5.KummerRenderFit

/-! # The principal coefficients are the sheared cometric in the given chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

theorem shear (e : Axes ξ) (k : Axial a)
    (l : ∀ i j, Z i j z = side a j (R i z).x) (T : ℝ) (i j : Ix) :
    HeatJet.moving Z ξ i j z = a.l j ((pulse T R ξ z).spatial.J (a.e i)) := by
  have q₀ : q (a.e i) = if i=0 then 1 else 0 := by
    simp only [←k.axis,k.basis 0 i,eq_comm (a:=0) (b:=i)]
  unfold HeatJet.moving
  conv_lhs => arg 2; arg 2; ext u; rw [e.slope u i z,l u j]
  simp only [Shift.J,transport_apply,map_sub,map_smul,
    smul_eq_mul,q₀,k.basis j i,eq_comm (a:=j) (b:=i)]
  by_cases h : i=0
  · simp only [pulse,Pulse.spatial,Shift.β,Pulse.total,Data.total,Data.scale,Data.neg,Pulse.axial,
      map_neg,map_sum,map_smul,side,ContinuousLinearMap.comp_apply,smul_eq_mul,ite_eq_left h,
      one_mul,sub_neg_eq_add,mul_comm]
  simp only [ite_eq_right h,mul_zero,zero_mul,sub_zero,Finset.sum_const_zero,add_zero]

theorem symbol_eq (e : Axes ξ) (k : Axial a)
    (l : ∀ i j, Z i j z = side a j (R i z).x) (T : ℝ)
    (n : ∀ i j, m i j z = co a b i j)
    (h : ∀ i j, Q.A i j z = HeatJet.original m Z ξ i j z) :
    symbol Q z = co a ((pulse T R ξ z).spatial.sharp b) := by
  let β := (pulse T R ξ z).spatial
  have u (i : Ix) : dualize a (fun j => HeatJet.moving Z ξ j i z) =
      (a.l i).comp β.J.toContinuousLinearMap := by
    simp_rw [shear e k l T]
    exact expand_dual a ((a.l i).comp β.J.toContinuousLinearMap)
  funext i j
  rw [symbol,h]
  simp only [HeatJet.original,HeatJet.evaluate,n]
  exact (form_co a b (fun l => HeatJet.moving Z ξ l i z) (fun l => HeatJet.moving Z ξ l j z)).trans
    (by rw [raised,u,u]; rfl)

end Ricci5.Render
