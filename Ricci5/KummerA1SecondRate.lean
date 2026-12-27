import Ricci5.KummerA1SecondGerm

/-! # Explicit growth of the mixed derivative of the second normal jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

theorem center_time (f : Smooth past F) (e : z ∈ past) :
    Dt (F ∘ center) z = Dt F (center z) := by
  have s : ContDiff ℝ ∞ center := contDiff_fst.prodMk contDiff_const
  have g : Smooth past (F ∘ center) := fun y l => (f (center y) l).comp y s.contDiffAt
  apply g.read _ e
  have b (u : ℝ) : center (line z (dir none) u) = line (center z) (dir none) u := by
    simp [center,line,dir,pin]
  simp only [Function.comp_apply,b]
  exact f.along _ e

theorem second_rate (a ε : ℝ) (e : z ∈ past) :
    X 0 (Dt (secondEntry (slopeMetric a ε))) (center z) =
      (ε*((1+a)/2)) * seconds ((a-1)/2) z := by
  have h := second_smooth a ε
  have v : center z ∈ past := e
  refine (h.swap _ _ v).trans ?_
  change Dt (X 0 (secondEntry (slopeMetric a ε))) (center z) = _
  rw [←center_time (h.partial (some 0)) e]
  have g := (pd_congr (second_center a ε) none e).trans
    ((seconds_smooth ((1+a)/2)).pscale (-ε) none e)
  change Dt _ z = -ε * Dt (seconds ((1+a)/2)) z at g
  rw [g, seconds_time _ e,show (1+a)/2-1=(a-1)/2 by ring]
  ring

end Sharp

end Ricci5.Kummer.AxisChart
