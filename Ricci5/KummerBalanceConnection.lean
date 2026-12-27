import Ricci5.KummerBalanceRelated

/-! # Trace of the removed axial term and the coefficient variation -/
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

omit [FiniteDimensional ℝ X] in
theorem axial_trace (a : Frame (Space X) Ix) (b : Sharp (Space X)) (x : X) :
    a.trace b (along x) = q (b q) • up x := by
  simp only [Frame.trace,along_apply,smul_smul,←Finset.sum_smul]
  rw [show (∑ i, q (b (a.l i)) * q (a.e i)) = q (b q) by
    simp_rw [mul_comm (q (b _))]; exact dual_sum a q q b]

namespace Pulse
variable (P : Pulse X I)

def clean (a : Frame (Space X) Ix) (f : Jet (Space X)) (d b : Sharp (Space X)) :=
  Adjust.velocity a b (P.spatial.sharp d) (Stripped.gradient f P.plain.raw)

def cleanD (a : Frame (Space X) Ix) (f : Jet (Space X)) (d : Sharp (Space X))
    (g : Jet (Space X)) (b : Sharp (Space X)) (x : Space X) :=
  Adjust.velocityD a g b (P.spatial.coord f) (P.spatial.sharp d)
    (Stripped.gradient f P.plain.raw) (Stripped.second f P.spatial.raw P.plain.raw) x

theorem clean_eq (s : P.spatial.Sym) (t : f.Metric d) :
    P.clean a f d b =
      traceConn a b (P.spatial.coord f) (P.spatial.sharp d) + q (b q) • up P.extra := by
  rw [clean,(P.adjustment f).trace a (P.spatial.coord_metric s t),axial_trace]

theorem cleanD_eq (s : P.spatial.Sym) (t : f.Metric d) (x : Space X) :
    P.cleanD a f d g b x =
      traceRate a g b (P.spatial.coord f) (P.spatial.sharp d) x +
        q (b q) • up (P.extraD x) + q (derivInv b (g.d x) q) • up P.extra := by
  rw [cleanD,(P.adjustment f).traceD a (P.spatial.coord_metric s t),alongD_apply,
    axial_trace,axial_trace]

end Pulse

end Ricci5.Balance
