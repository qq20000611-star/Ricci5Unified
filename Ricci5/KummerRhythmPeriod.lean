import Ricci5.KummerCanvasFollows
import Ricci5.KummerCascadeSmall

/-! # All four axial slots as a periodic, reflection-compatible path on the circle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rhythm

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}

def make (g : Slot → Spin) : Stroke := (g .v,g .z,g .zz,g .t)
def line (L : Setup) (l : ℝ) (X : Setup.Triple) (t u : ℝ) := make (axis L l X t u)
def path (L : Setup) (l : ℝ) (X : Setup.Triple) : Canvas.Path :=
  fun t y => line L l X t (y : ℂ).arg

theorem value (L : Setup) (l : ℝ) (X : Setup.Triple) (t : ℝ) (y : Circle) :
    (path L l X t y).value = raw L l X t y := rfl

theorem inside (m : t ∈ Ico 0 (duration L)) (u : ℝ) : (L.b+t,u) ∈ L.slab.strip :=
  ⟨(Reading.clock m u).1,(Reading.clock m u).2.le⟩

variable (h : X ∈ L.ball l) (m : t ∈ Ico 0 (duration L))
include h m

theorem read (u : ℝ) : path L l X t (Circle.exp u) = line L l X t u := by
  obtain ⟨n,e⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp u))
  unfold path line
  rw [e]
  apply congrArg make
  funext s i
  have p := (Setup.field_regular h i).1.period (AxialFamily.circ h i) s
  exact ((p _ (inside m u)).int_mul n) u

theorem parity (u : ℝ) (s : Slot) :
    Terminal.sign s • axis L l X t (-u) s = axis L l X t u s := by
  funext i
  have p := (Setup.field_regular h i).1
  exact p.reflect.equal p (fun y e => by
    simpa only [Terminal.reflect,Terminal.sign,one_mul] using AxialFamily.mirror h i y e)
    s (inside m u)

theorem turn (g : G) (y : Circle) :
    path L l X t y = Mount.turn (Canvas.parity g) (path L l X t (mirror g y)) := by
  by_cases j : g.toAdd.2 = 0
  · simp [mirror,Canvas.parity,j]
  obtain ⟨u,rfl⟩ : ∃ u, Circle.exp u = y := ⟨_,Circle.exp_arg y⟩
  simp only [mirror,Canvas.parity,j,ite_false,←Circle.exp_neg,read h m]
  have b := parity h m u
  symm
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa only [Terminal.sign,one_smul] using! b .v
  · exact b .z
  · simpa only [Terminal.sign,one_smul] using! b .zz
  · simpa only [Terminal.sign,one_smul] using! b .t

end Ricci5.Rhythm
