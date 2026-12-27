import Ricci5.KummerSafetyPrice

/-! # The normalized solution estimates control the actual central fibre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

open Reading (center)
open Convey (Expanded Zone)
open CapLens (carry)

def far (q : Probe a) (U : Tensor) := live (component U) (q.t,q.x)
def cap (q : Core a) (U : Tensor) := live (carry q.mass q.b q.d U) (q.t,q.origin)

theorem far_estimate (k : Expanded c a U M) (q : Probe a) (j : J) :
    |far q U j| ≤ M * Reading.weight L c q.t q.x := by
  have m : (center a.T q.radius q.t,(0:E)) ∈ Zone :=
    ⟨Weighted.sub _ q.valid.admits.mark,by simp⟩
  have h := (k (.inl q) j).bound.sup [] (by decide) _ m
  change |(Reading.weight L c q.t q.x)⁻¹ *
    component U j ((Lens.zoom q.shift q.radius q.x).act (center a.T q.radius q.t,0))| ≤ M at h
  have d : (Lens.zoom q.shift q.radius q.x).act (center a.T q.radius q.t,0) =
      (q.t,q.x) := q.valid.admits.reconstruct _
  rw [d,abs_mul,abs_inv,abs_of_pos (q.valid.positive _)] at h
  rw [mul_comm M]
  exact (inv_mul_le_iff₀ (q.valid.positive _)).mp h

theorem cap_estimate (k : Expanded c a U M) (q : Core a) (j : J) :
    q.gain c * |cap q U j| ≤ M := by
  have m : (center a.T q.radius q.t,(0:E)) ∈ Zone :=
    ⟨Weighted.sub _ q.admits.mark,by simp⟩
  have h := (k (.inr q) j).bound.sup [] (by decide) _ m
  change |q.gain c * carry q.mass q.b q.d U j
    ((Lens.zoom q.shift q.radius q.origin).act (center a.T q.radius q.t,0))| ≤ M at h
  have d : (Lens.zoom q.shift q.radius q.origin).act (center a.T q.radius q.t,0) =
      (q.t,q.origin) := q.admits.reconstruct _
  rw [d,abs_mul,abs_of_pos (q.gain_pos _)] at h
  exact h

end Ricci5.Safety
