import Ricci5.KummerFluxAlgebra
import Ricci5.KummerWeldBridge
import Ricci5.KummerPortalScale

/-! # Ricci energy under sheet transports and chart magnification -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space Sharp Change)
open ALE (Spin)
open Pencil (Sheet Stroke Input)
open Canvas (Room sample frame)
open BaseMetric (height lateral Good)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

def sampled (H : Sheet C2) (v : Stroke) (V : J → Field) (z : Y) :=
  energy (H.input v (lateral z.2)) (sample V z)

theorem metric {G : Input C2} (m : G.Valid h) :
    (Weld.realize G h).g.Metric (Weld.realize G h).B :=
  G.shift.coord_metric m.shear m.total

theorem carries {G D : Input C2} {k : Jet Room} {C : Change Room}
    (e : (Weld.realize G h).Carries (Weld.realize D k) C) (m : G.Valid h) (n : D.Valid k) :
    energy G h = energy D k := by
  rw [← realized m,← realized n]
  exact Fluid.pulls e.actual (metric n) (metric m) frame frame

theorem pull {τ : Transition x} {ψ : C2 → C2}
    (e : Canvas.Bridge τ 1 ψ) (g : τ.Transports V W)
    (f : Mount.Fits H K ψ v.value (lateral x))
    (m : Canvas.Ready T H v V (t,x)) (n : Canvas.Ready T K v W (t,τ.φ x)) :
    sampled H v V (t,x) = sampled K v W (t,τ.φ x) := by
  have u := Weld.link e g f (by rw [Mount.turn_one]; exact m) n
  rw [Mount.turn_one] at u
  exact carries u m.valid n.valid

theorem magnify (m : Canvas.Ready T K v V z)
    (f : Magnify.Matches r s H K w.value q) (d : Magnify.Related r s v w)
    (l : lateral z.2 = r • q) :
    energy (H.input w q) ((sample V z).dilate r) = r^4 * sampled K v V z := by
  have n := m.sound.regular
  rw [l] at n
  unfold sampled
  rw [← scaled]
  refine replace ?_ ?_ _
  · rw [l]
    exact f.back d n
  rw [l]
  exact f.shear d n

end Ricci5.Flux

