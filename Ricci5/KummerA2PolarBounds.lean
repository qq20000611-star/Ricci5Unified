import Ricci5.KummerA2Symmetrize

/-! # Projection preserves all three parabolic seminorms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

theorem polar_bound {x y : ℝ} (hs : |s| = 1) (p : |x| ≤ M) (q : |y| ≤ M) :
    |(x+s*y)/2| ≤ M := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,hs,one_mul]
  linarith

theorem polar_diff {z y : Y} (hs : |s| = 1) (q : |F y-F z| ≤ M)
    (r : |F (inversion.apply y) - F (inversion.apply z)| ≤ M) :
    |polar s F y-polar s F z| ≤ M := by
  rw [show polar s F y-polar s F z =
    (F y-F z + s*(F (inversion.apply y) - F (inversion.apply z)))/2 by unfold polar; ring]
  exact polar_bound hs q r

theorem Bdd.polarize (f : Bdd D F M) (g : Bdd D' F M)
    (j : MapsTo inversion.apply D D') (hs : |s| = 1) : Bdd D (polar s F) M :=
  fun z hz => polar_bound hs (f z hz) (g _ (j hz))

theorem Osc.polarize (f : Osc D F p M) (g : Osc D' F p M)
    (j : MapsTo inversion.apply D D') (hs : |s| = 1) : Osc D (polar s F) p M :=
  fun _ x _ y _ h r => polar_diff hs (f x y h r) (g (j x) (j y) h r.invert)

theorem Tick.polarize (f : Tick D F p M) (g : Tick D' F p M)
    (j : MapsTo inversion.apply D D') (hs : |s| = 1) : Tick D (polar s F) p M := by
  intro z x y hy t h r e
  exact polar_diff hs (f x hy h r e)
    (g (j x) (j hy) h r.invert (by simp [e]))

end Ricci5.Kummer.AxisHeat
