import Ricci5.KummerBalanceBend

/-! # The formal derivative of the drift contains no third derivative of the phase -/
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

omit [FiniteDimensional ℝ X] in
theorem driftD (i j : Ix) :
    speedD T Q w Z ξ z i j =
      ds i (w j) z + a.l j (up (P.motionD (a.e i))) +
        q (b q) * a.l j (up (P.extraD (a.e i))) +
        ds i (Q.A 0 0) z * a.l j (up P.extra) := by
  simp only [speedD,r.heat,r.value,r.derivative,r.change,r.principal,Pulse.motionD,Pulse.extraD,
    Pulse.extra,neg_apply,sum_apply,smul_apply,map_neg,map_sum,map_smul,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,Finset.mul_sum]
  have h (i : I) (v p : ℝ) : v * (p * P.bend i) = p * (P.bend i * v) := by ring
  simp_rw [h,mul_comm (a.l j (up ((P.vector _).d (a.e i)))) (P.speed _)]
  ring

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem dc_symbol {U : Ix → Ix → HeatJet.Jet (symbol Q z)}
    (s : Record a g b dt U)
    (e : ∀ i, ds i (Q.A 0 0) z = (U 0 0).d i) (i : Ix) :
    ds i (Q.A 0 0) z = q (derivInv b (g.d (a.e i)) q) := by
  rw [e,s.diff,r.basis.axis,derivInv_apply,map_neg,s.metric.dual]

end Fits

end Ricci5.Balance
