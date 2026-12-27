import Ricci5.KummerReductionModel

/-! # Smooth quotients of the linear and quadratic parts with the jet as a free variable -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reduction

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual Kummer.AxisHeat
open Pencil
open Canvas (Room)
open Parametrix AtlasHeat Upgrade Cylinder Tracking
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : D} {T α : ℝ} {z : Y} {p : Ultrafilter ℕ} {δ ε g r : ℕ → ℝ}
  {F : ℕ → Y → D} {V : ℕ → Y → Jet Room} {h : Jet Room}

variable {M : Model D}
abbrev Args (D : Type) := (D × Jet Room) × ℝ

def correction (M : Model D) (y w : Room) (t : Args D) :=
  (M.input (t.1.1,t.2)).linear Canvas.frame t.1.2 y w

def nonlinear (M : Model D) (y w : Room) (t : Args D × ℝ) :=
  (M.input (t.1.1.1,t.1.2)).high Canvas.frame t.1.1.2 y w (t.2 • t.1.1.2)

def pull (M : Model D) (t : Args D) := M.input (t.1.1,t.2)

namespace Ready
variable (m : Ready M e)
include m

theorem pull_smooth (h : Jet Room) : ContDiffAt ℝ ∞ (pull M) ((e,h),0) := by
  have d := m.smooth.comp (f:=fun t : Args D => (t.1.1,t.2)) ((e,h),0)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact d

theorem linear (h : Jet Room) (y w : Room) :
    ContDiffAt ℝ ∞ (correction M y w) ((e,h),0) :=
  Pencil.Input.linear_smooth (J:=pull M) (V:=fun t : Args D => t.1.2)
    Canvas.frame y w (m.pull_smooth h) m.pos contDiffAt_fst.snd

theorem high (h : Jet Room) (y w : Room) :
    ContDiffAt ℝ ∞ (nonlinear M y w) (((e,h),0),0) := by
  let P := fun t : Args D × ℝ => t.1.1.2
  have a : ContDiffAt ℝ ∞ P (((e,h),0),0) := contDiffAt_fst.fst.snd
  have k := (m.pull_smooth h).comp (((e,h),0),(0:ℝ)) contDiffAt_fst
  exact Pencil.Input.high_smooth (J:=fun t => pull M t.1) (R:=P) (V:=fun t => t.2 • P t)
    Canvas.frame y w k m.pos (contDiffAt_snd.smul a)
    (by rw [zero_smul,add_zero]; exact m.pos) a

theorem factor [FiniteDimensional ℝ D] (h : Jet Room) (y w : Room) :
    Division.Factors (correction M y w) Prod.snd ((e,h),0) := by
  have s := m.linear h y w
  exact ⟨Division.split _,Division.smooth_split s,
    Division.first s (Eventually.of_forall fun t => m.silent t.1 t.2 y w)⟩

end Ready

end Ricci5.Reduction
