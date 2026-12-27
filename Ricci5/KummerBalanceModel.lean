import Ricci5.KummerBalancePhase

/-! # A compensated drift uses only the first two derivatives of the cycle -/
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

variable {I : Type*} [Fintype I]
open Parametrix Upgrade
variable {J : Type*} {Q : AtlasHeat.Coeff J} {T α : ℝ} {z : Y} {ξ : I → Field}
  {Z : I → Ix → Field} {w : Ix → Field} {m : Ix → Ix → Field}

open AtlasHeat (ds)
open HeatJet (code ph frame symbol)
variable {P : Pulse X I}

structure Fits (P : Pulse X I) (a : Frame (Space X) Ix) (b : Sharp (Space X))
    (T : ℝ) (Q : AtlasHeat.Coeff J) (z : Y) (Z : I → Ix → Field) (ξ : I → Field) : Prop where
  basis : Axial a
  coefficient : symbol Q z = co a b
  entries : ∀ i j, (P.vector i).take a (symbol Q z) b (side a j) = code T Q z (Z i j)
  slope : ∀ i j, ds j (ξ i) z = if j=0 then P.slope i else 0
  bend : ∀ i j k, ds k (ds j (ξ i)) z = if j=0 then (if k=0 then P.bend i else 0) else 0
  speed : ∀ i, AtlasHeat.rate T (ξ i) z = P.speed i

namespace Fits
variable (r : Fits P a b T Q z Z ξ)
include r

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem prolonged (i : I) (j : Ix) :
    ph Q z (ξ i) j =
      if j=0 then (P.axial i).take a (symbol Q z) b Data.test else 0 := by
  have h (k : Ix) : q (a.e k) = if k=0 then 1 else 0 := by
    simp only [←r.basis.axis,r.basis.basis 0 k,eq_comm (a:=0) (b:=k)]
  by_cases t : j=0
  · rw [ite_eq_left t]
    apply HeatJet.Jet.ext
    · exact (r.slope i j).trans (ite_eq_left t)
    · ext k
      change ds k (ds j (ξ i)) z = P.bend i * q (a.e k)
      rw [r.bend,ite_eq_left t,h]; split <;> simp
    simp [ph,HeatJet.prolong,Data.take,Pulse.axial]
  rw [ite_eq_right t]
  apply HeatJet.Jet.ext
  · exact (r.slope i j).trans (ite_eq_right t)
  · ext k
    exact (r.bend i j k).trans (ite_eq_right t)
  rfl

theorem counter : Counter a P.spatial P.temporal b (frame T Q z Z ξ) := by
  intro i j
  change _ = entry i j - if i=0 then P.total.take a _ b (side a j) else _
  unfold Pulse.total
  simp only [frame,entry,r.prolonged,Data.take_neg,Data.take_total,Data.take_scale _ _ _ _ _ _ r.coefficient,
    r.entries]
  split_ifs <;> simp

end Fits

end Ricci5.Balance
