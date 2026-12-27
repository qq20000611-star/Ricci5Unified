import Ricci5.KummerCoreArithmetic
import Ricci5.KummerExceptionalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A point of the resolution chooses the unique marked tip in whose
quarter-ball it lies. The choice may change only in the flat exterior. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric

def tipAt (y : Resolved) : Tip := by
  classical
  exact if h : ∃ b, blowdown y ∈ tipBall b then h.choose else 0

theorem tipAt_of_mem {b : Tip} {y : Resolved} (h : blowdown y ∈ tipBall b) :
    tipAt y = b := by
  have ex : ∃ c, blowdown y ∈ tipBall c := ⟨b,h⟩
  rw [tipAt,dite_eq_left ex]
  by_contra ne
  exact disjoint_left.mp (quotient_balls_disjoint ne) ex.choose_spec h

theorem tipAt_cap (b : Tip) (s : Bool) (p : affineDomain) :
    tipAt (chartParam b s p) = b :=
  tipAt_of_mem ((mem_tipBall_iff b _).mpr
    ((param_mem b s p).1.trans (by core_bound)))

theorem tipAt_line (b : Tip) (s : Bool) (z : ℂ) : tipAt (exceptionalLine b s z) = b :=
  tipAt_cap b s (boltParameter z)

theorem tipAt_locally (P : BackgroundScale) (y : Resolved) :
    (∀ᶠ z in 𝓝 y, tipAt z = tipAt y) ∨ y ∈ exterior P.S := by
  by_cases h : ∃ b, blowdown y ∈ tipBall b
  · obtain ⟨b,hb⟩ := h
    left
    have near := (isOpen_lt ((continuous_radius b).comp continuous_blowdown)
      continuous_const).mem_nhds ((mem_tipBall_iff b _).mp hb)
    filter_upwards [near] with z hz
    exact (tipAt_of_mem ((mem_tipBall_iff b _).mpr hz)).trans (tipAt_of_mem hb).symm
  · right
    intro b hit
    exact h ⟨b,(mem_tipBall_iff b _).mpr (hit.1.trans_lt (by core_bound))⟩

end Ricci5.Kummer.RealGeometry
