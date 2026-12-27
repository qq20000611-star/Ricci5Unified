import Ricci5.KummerB4Exterior
import Ricci5.KummerB4Regular
import Ricci5.KummerB4Models
import Ricci5.KummerB4Frozen

/-! # The full flat source and its Fermi transfer -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

structure RegularPoint (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  f : Form V
  b : Sharp V
  h : Jet V
  r : Sharp V
  k : ℝ
  dt : Form V

namespace RegularPoint
variable (P : RegularPoint V) (a : Frame V ι)
def metric := Jet.const P.f + P.h
def source (x y : V) :=
  regularHeat a P.b P.h P.dt x y + regularQ a P.f P.b P.h P.k P.r x y

structure Valid : Prop where
  flat : (Jet.const P.f).Metric P.b
  sym : P.h.Sym
  curved : P.metric.Metric P.r

/-- The motion and the correction of the reference connection are evaluated
    on the full regular metric. The lapse is spatially constant. -/
structure Fermi (c : Change V) (l : Jet V) (u : Sharp V)
    (g : Jet V) (d : Sharp V) (t : Form V) (U : V) (D : V → V) where
  valid : P.Valid
  back : Jet V
  sharp : Sharp V
  base : c.Pulls (Jet.const P.f) back
  inv : back.Metric sharp
  pulls : c.Pulls P.metric g
  positive : g.Metric d
  velocity : V
  gradient : V → V
  motion : Motion c P.metric P.dt t velocity gradient
  gauge : U = velocity + P.k • reference a back sharp l u d
  gaugeD : D = gradient + P.k • referenceD a back sharp l u g d

variable {P a} {c : Change V} {l g : Jet V} {u d : Sharp V} {t : Form V} {U : V} {D : V → V}

theorem Fermi.match_source (e : P.Fermi a c l u g d t U D) (x y : V) :
    residual a P.k l u g d t U D x y = P.source a (c.J x) (c.J y) := by
  refine (congrArg₂ (fun s z => residual a P.k l u g d t s z x y) e.gauge e.gaugeD).trans ?_
  rw [e.pulls.exterior e.valid.curved e.positive e.base e.valid.flat e.inv e.motion,
    source,metric,regular_split a e.valid.flat e.valid.sym e.valid.curved]
end RegularPoint

end Ricci5.Kummer.Residual
