import Ricci5.KummerBalanceConnection

/-! # Regular drift recovers the full formal velocities used by the heat equations -/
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

theorem actual (s : P.spatial.Sym) (m : f.Metric d)
    (e : ∀ i, w i z = a.l i (u-P.clean a f d b)) :
    Bochner.speed T Q w Z ξ z =
    components a (up P.motion+u - traceConn a b (P.spatial.coord f) (P.spatial.sharp d)) := by
  funext i
  rw [r.drift,e,P.clean_eq s m]
  simp only [components,map_add,map_sub,map_smul,smul_eq_mul]
  ring

theorem actualD (s : P.spatial.Sym) (m : f.Metric d)
    (e : ∀ i j, ds i (w j) z = a.l j (du (a.e i)-P.cleanD a f d g b (a.e i)))
    {U : Ix → Ix → HeatJet.Jet (symbol Q z)}
    (o : Record a g b dt U)
    (v : ∀ i, ds i (Q.A 0 0) z = (U 0 0).d i) :
    speedD T Q w Z ξ z =
    rate a ((⇑(up.comp P.motionD) + ⇑du) -
      traceRate a g b (P.spatial.coord f) (P.spatial.sharp d)) := by
  funext i j
  rw [r.driftD,e,r.dc_symbol o v,P.cleanD_eq s m]
  simp only [rate,Pi.sub_apply,Pi.add_apply,ContinuousLinearMap.comp_apply,map_add,
    map_sub,map_smul,smul_eq_mul]
  ring

end Fits

end Ricci5.Balance
