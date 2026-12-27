import Ricci5.KummerHorizonCartesian
import Ricci5.KummerOutsideNearest
import Ricci5.KummerTrackingProfile
import Ricci5.KummerCapLensGerm

/-! # Physical frozen metric jets in moving exterior coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Outside (ρ Above component close)
open Upgrade Cylinder Tracking
open Lens (inspectAll)
variable {d : Bool} {b₀ : Tip} {s : Fits S} {m : E} {Z : Y}

def fieldAt (s : Fits S) (v : Spin) (t r : ℝ) (x : E) :=
  inspectAll 1 t r x (component (Frozen.model s v))

def packet (s : Fits S) (v : Spin) (t r : ℝ) (x : E) (z : Y) : State :=
  CapLens.data (fieldAt s v t r x) z

theorem live_at (s : Fits S) (v : Spin) (t r : ℝ) (x : E) (z : Y) :
    live (fieldAt s v t r x) z =
      live (component (Frozen.model s v)) (t+r^2*z.1,x+r • z.2) := by
  rw [fieldAt,Lens.live_all,one_smul]; rfl

theorem packet_eq (s : Fits S) (h : Mark.Band v) (k : 0 < ρ (x+r • z.2)) (t : ℝ) :
    packet s v t r x z = pair (fun y => live (fieldAt s v t r x) (z.1,y)) z.2 := by
  have m : (ProductAtlas.sq (live (fieldAt s v t r x) z)).PosDef := by
    rw [live_at]; exact positive s k h _
  exact (read_pair (U:=fieldAt s v t r x) (x:=z.2) (t:=z.1) EventuallyEq.rfl m).symm

theorem packet_close (s : Fits S) (e : close x y) (v : Spin) (t r : ℝ) (z : Y) :
    packet s v t r x z = packet s v t r y z := by
  have q : fieldAt s v t r x = fieldAt s v t r y := by
    funext j w
    exact congrArg (fun q : ℝ => 1*q)
      (Outside.agree (Outside.close_add e (r • w.2)) _ (t+r^2*w.1) j)
  rw [packet,packet,q]

theorem packet_of (s : Fits S) (h : Mark.Band v) (k : 0 < ρ (x+r • z.2)) (t : ℝ)
    {G : E → Fibre}
    (e : ∀ᶠ y in 𝓝 z.2, live (component (Frozen.model s v))
        (t+r^2*z.1,x+r • y) = G y) : packet s v t r x z = pair G z.2 := by
  have g : G =ᶠ[𝓝 z.2] fun y => live (fieldAt s v t r x) (z.1,y) := by
    filter_upwards [e] with y v
    rw [live_at]; exact v.symm
  have m : (ProductAtlas.sq (live (fieldAt s v t r x) z)).PosDef := by
    rw [live_at]; exact positive s k h _
  exact (read_pair (U:=fieldAt s v t r x) g m).symm

end Ricci5.Horizon
