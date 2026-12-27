import Ricci5.KummerBalanceModel

/-! # Time and coefficient variations along an axial phase -/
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

namespace Fits
variable (r : Fits P a b T Q z Z ξ)
include r

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem heat (i : I) :
    Q.principal T (ξ i) z = P.speed i - Q.A 0 0 z * P.bend i := by
  simp [AtlasHeat.Coeff.principal,r.speed,r.bend,mul_ite]

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem change (i : I) (k : Ix) :
    variation Q k (ξ i) z = ds k (Q.A 0 0) z * P.bend i := by
  simp [variation,r.bend,mul_ite]

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem value (i : I) (j : Ix) :
    Z i j z = a.l j (up (P.vector i).x) :=
  congrArg HeatJet.Jet.v (r.entries i j).symm

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem derivative (i : I) (j k : Ix) :
    ds k (Z i j) z = a.l j (up ((P.vector i).d (a.e k))) :=
  congrArg (fun L => HeatJet.Jet.d L k) (r.entries i j).symm

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem principal : Q.A 0 0 z = q (b q) := by
  change symbol Q z 0 0 = _
  rw [r.coefficient,co,r.basis.axis]

omit [FiniteDimensional ℝ X] in
theorem drift (j : Ix) :
    Bochner.speed T Q w Z ξ z j =
      w j z + a.l j (up P.motion) + q (b q) * a.l j (up P.extra) := by
  simp only [Bochner.speed,Compensate.rawDrift,r.heat,r.value,r.principal,Pulse.motion,Pulse.extra,
    map_neg,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  have l (i : I) : a.l j (up (P.vector i).x) * (q (b q) * P.bend i) =
      q (b q) * (P.bend i * a.l j (up (P.vector i).x)) := by ring
  simp_rw [l,mul_comm (a.l j (up (P.vector _).x)) (P.speed _)]
  ring

end Fits

end Ricci5.Balance
