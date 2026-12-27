import Ricci5.KummerCapLensFrame

/-! # Pulling local fields into constant rescaled frames -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

def carry (r : ℝ) (b : Tip) (d : Bool) (U : Tensor) : J → Field :=
  view (frame r) (fun j z => slice b d U j (change (frame r) z))

theorem carry_at (r : ℝ) (b : Tip) (d : Bool) (U : Tensor) (z : Y) :
    live (carry r b d U) z = assign (frame r) (live (slice b d U) (change (frame r) z)) := rfl

theorem carry_second (m : lateral (frame r x) ∈ affineDomain) (h : RegularField T α U)
    (k : Fraction α) (p : 0 < T) (e : t ∈ Icc 0 T) (j : J) :
    Second T α (carry r b d U j) (t,x) :=
  view_second (frame r) p (fun i => Second.comp (g:=frame r) (z:=(t,x)) k
    (frame r).contDiff.contDiffAt (second m h e i)) j

theorem carry_smooth (m : lateral (frame r x) ∈ affineDomain) (h : RegularField T α U)
    (k : Fraction α) (p : 0 < T) (e : t ∈ Icc 0 T) (j : J) :
    Smooth T (carry r b d U j) (t,x) :=
  (carry_second m h k p e j).smooth.self_of_nhdsWithin e

theorem carry_positive (g : 0 < r) (m : lateral (frame r x) ∈ affineDomain)
    (h : Admissible T α W) (e : t ∈ Icc 0 T) :
    (ProductAtlas.sq (live (carry r b d W) (t,x))).PosDef :=
  linear_pos (basis g) (positive m h e)

def step (x : E) (g : 0 < r) : Transition x where
  φ := frame r
  smooth := (frame r).contDiff.contDiffAt
  L := basis g
  jac := (frame r).hasFDerivAt.fderiv.symm

theorem transports (g : 0 < r) (m : lateral (frame r x) ∈ affineDomain)
    (l : height (frame r x) ∈ a.map.target) (U : Tensor) :
    (step x g).Transports (carry r b d U) ((site b d a).take U) := by
  filter_upwards [((frame r).continuous.tendsto x).eventually (nearby m l b d)] with y k t
  rw [show fderiv ℝ (step x g).φ y = frame r from (frame r).hasFDerivAt.fderiv,carry_at]
  exact congrArg (assign (frame r)) (agree (b:=b) (d:=d) k.1 k.2 U t)

end Ricci5.CapLens
