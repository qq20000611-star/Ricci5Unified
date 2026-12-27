import Ricci5.KummerMainCapEquation
import Ricci5.KummerALEBox

/-! # Recombination and elimination on the regular five-dimensional box -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open Residual ALE
open scoped Matrix.Norms.Operator
variable {K F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Triple} {B : Fn} {R : Point → Patch → Blocks} {H C : ℝ}

def capForce (s : Setup) (l : ℝ) (E : Triple) (B : Fn) (R : Point → Patch → Blocks) :=
  s.projectedForce l E B (fun y => tangential (R y))

def capZones (k : s.Separated H l) (h : u ∈ s.domain) (x : Patch) :=
  k.zone h (Real.sqrt (x.val 0))

theorem cap_support (k : s.Separated H l) (d : 12 ≤ H) (h : u ∈ s.domain)
    (b : E ∈ s.ball l) (Λ : Period) :
    Supported (fun i => (capZones k h i).Core) (multiplier (s.period l E u) Λ) := by
  intro i j
  have z : H * s.ref l u < Real.sqrt (i.val 0) := lt_of_not_ge j
  apply multiplier_support (physical_regular h k.pos b)
  change 6 * s.actual l E u ≤ _
  have y := mul_le_mul_of_nonneg_right d (ref_pos h k.pos).le
  linarith [(comparable h k.pos b).2]

structure CapSplit (k : s.Separated H l) (h : u ∈ s.domain)
    (E : Triple) (T : Transfer (capZones k h) K F Blocks) (R : Patch → Blocks) where
  P : Patch → Blocks
  S : K → F
  Λ : Period
  exterior : ∀ i, (capZones k h i).Far → R i = T.lift S i
  outer : ∀ y, S y + T.exteriorError R S P y = 0
  inner : ∀ i, P i + T.interiorError R S P i = multiplier (s.period l E u) Λ i

theorem eliminate_cap {k : s.Separated H l} {h : u ∈ s.domain}
    {T : Transfer (capZones k h) K F Blocks} (x : CapSplit k h E T (R u))
    (d : 12 ≤ H) (b : E ∈ s.ball l)
    (e : s.PhaseEquation l E E B (s.completeForce (s.capForce l E B R))) :
    x.Λ = 0 ∧ R u = 0 := by
  have m := Assembly.recombine x.exterior x.outer x.inner (cap_support k d h b x.Λ)
  have g := physical_regular h k.pos b
  have q : Testable (s.actual l E u) (tangential (R u)) := by
    rw [m]; exact testable_multiplier g _
  have p := projected_zero (R:=fun y => tangential (R y)) h k.pos b q e
  rw [m,box_project g] at p
  exact ⟨p,by rw [m,p,ALE.multiplier_zero]⟩

theorem CapSplit.support {k : s.Separated H l} {h : u ∈ s.domain}
    {T : Transfer (capZones k h) K F Blocks} (x : CapSplit k h E T (R u)) :
    Supported T.image x.S := by
  intro i p
  have e := x.outer i
  rw [Transfer.exteriorError,T.support _ _ p,add_zero] at e
  exact e

end Setup

end Ricci5.Kummer.Main
