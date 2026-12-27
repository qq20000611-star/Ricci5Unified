import Ricci5.KummerOpticsTrace
import Ricci5.KummerReadingDetection

/-! # Exact inhomogeneous equation in both families of charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

variable {v : Outside.Modes n}

def forcing (c : ℝ) (q : RingAt a) (F : Tensor) (j : J) :=
  radius q ^ 2 • (chart c q).view F j

theorem probe_equation (q : Probe a) (h : a.Reply W v U) (m : z ∈ slab 1)
    (r : ‖z.2‖ ≤ 2) (c : ℝ) (j : J) :
    (q.reader c).law.act 1 ((q.reader c).view U) j z =
      forcing c (.inl q) (Core.rhs (i:=a) W U v) j z := by
  let y := (OuterPoint.locate a q.t q.x).act z
  refine (q.valid.action h.regular m r c j).trans ?_
  change q.gain c*q.radius^2*a.law U y.1 y.2 j = q.radius^2*(q.gain c*
    Outside.component (Core.rhs (i:=a) W U v) j y)
  have b : 0 < Outside.ρ y.2 := q.valid.clear r
  rw [h.law (q.valid.maps m) b,Outside.component_eq b,mul_comm (q.gain c),mul_assoc]
  rfl

theorem equation (q : RingAt a) (h : a.Reply W v U) (m : z ∈ slab 1)
    (r : ‖z.2‖ ≤ 2) (c : ℝ) (j : J) :
    (chart c q).law.act 1 ((chart c q).view U) j z =
      forcing c q (Core.rhs (i:=a) W U v) j z := by
  rcases q with q|q
  · exact probe_equation q h m r c j
  exact q.action h m r c j

theorem force_add (q : RingAt a) (c : ℝ) (W U : Tensor) (j : J) :
    forcing c q (W+U) j = forcing c q W j + forcing c q U j := by
  rw [forcing,forcing,forcing,map_add,Pi.add_apply,smul_add]

end Ricci5.Optics
