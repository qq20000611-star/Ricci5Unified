import Ricci5.KummerMotionOrbit

/-! # Time-preserving flow coordinates and their global auxiliary inverse -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

structure Pair (F G : Map) : Prop where
  direct : ContDiff ℝ ∞ F
  inverse : ContDiff ℝ ∞ G
  left : ∀ z, G (move F z) = z.2
  right : ∀ z, F (move G z) = z.2

namespace Pair

theorem homeo (r : Pair F G) : ∃ h : Z ≃ₜ Z, ⇑h = move F ∧ ⇑h.symm = move G := by
  exact ⟨⟨⟨move F,move G,fun z => Prod.ext rfl (r.left z),fun z => Prod.ext rfl (r.right z)⟩,
    continuous_fst.prodMk r.direct.continuous,continuous_fst.prodMk r.inverse.continuous⟩,rfl,rfl⟩

theorem inverse_left (r : Pair F G) (z : Z) : move G (move F z) = z := Prod.ext rfl (r.left z)

theorem inverse_right (r : Pair F G) (z : Z) : move F (move G z) = z := Prod.ext rfl (r.right z)

end Pair

namespace Orbits
variable {V : Z → Z} (b : Orbits V)

def travel (s : ℝ) (z : Z) := (b.go (z.1-s) (s,z.2)).2
def origin (s : ℝ) (z : Z) := (b.go (s-z.1) z).2

theorem travel_eq (s : ℝ) (z : Z) : move (b.travel s) z = b.go (z.1-s) (s,z.2) :=
  Prod.ext (by rw [b.time]; change z.1 = z.1 - s + s; ring) rfl

theorem origin_eq (s : ℝ) (z : Z) : (s,b.origin s z) = b.go (s-z.1) z :=
  Prod.ext (by rw [b.time]; ring) rfl

theorem start (s : ℝ) (x : Space5) : b.travel s (s,x) = x := by simp [travel,b.init]

theorem diffeo (s : ℝ) : Pair (b.travel s) (b.origin s) := by
  constructor
  · exact (b.smooth.comp ((contDiff_fst.sub contDiff_const).prodMk
      (contDiff_const.prodMk contDiff_snd))).snd
  · exact (b.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_id)).snd
  · intro z
    rw [origin,show (move (b.travel s) z).1 = z.1 from rfl,b.travel_eq,b.add]
    simp [b.init]
  intro z
  change (b.go (z.1-s) (s,b.origin s z)).2 = _
  rw [b.origin_eq,b.add]
  simp [b.init]

theorem velocity (s : ℝ) (z : Z) :
    HasDerivAt (fun t => b.travel s (t,z.2)) (V (move (b.travel s) z)).2 z.1 := by
  rw [b.travel_eq]
  have r := (b.deriv (z.1-s) (s,z.2)).scomp z.1 ((hasDerivAt_id' z.1).sub_const s)
  rw [one_smul] at r
  exact (ContinuousLinearMap.snd ℝ ℝ Space5).hasFDerivAt.comp_hasDerivAt _ r

end Orbits

end Ricci5.Motion
