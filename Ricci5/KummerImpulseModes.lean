import Ricci5.KummerImpulseStationary

/-! # Decay of the periodic response in reduced windows -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Impulse

open Kummer Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix
open Weighted Metric Cylinder Upgrade
open Outside (duration duration_pos ρ component)
open Outer (physical angles)
open Reading Panel CapLens Optics
open Kummer.Main (Setup)
open BaseMetric (lateral height)
open Lens (zoom)
variable [FlatShape] {L : Setup} {c : ℝ} {a : Stage L} {n : ℕ} {j : J}
    {e : 0 ≤ c+1} {p : Ultrafilter ℕ} {z y : Y} {b : Bool} {x : E} {T t s r α : ℝ}
    {U : Tensor}

variable {B : ℕ → Stage L} (Q : ∀ i, Probe (B i))
open Kummer.Radial
open Tracking (Track)

open Panel.Stage.Series

theorem modes {v : ℕ → Outside.Modes n} (d : Tendsto v p (𝓝 0)) (j : J) (z : Y) :
    Decays p 1 L.p.α (fun i y =>
      Outside.base L.z (duration L) (v i) j (localize (Q i) y)) z := by
  let G (k : Outer.Key n (parity (odd j))) := Outer.control Outer.aligned (duration L)
    L.z (parity_sq (odd j)) k
  let F (k : Outer.Key n (parity (odd j))) :=
    Outer.pulse (duration L/4) (duration L/2) (G k)
  have f (k) : ContDiff ℝ ∞ (F k) := Outer.pulse_smooth
    (Outer.control_spec Outer.aligned _ _ (parity_sq (odd j)) k).1.smooth _ _
  have u (k) : Decays p 1 L.p.α
      (fun i y => F k (localize (Q i) y) * v i j k) z :=
    (scalar_zero (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp d j) k) _ _ _).mul (mode Q (f k) p z)
  apply (Decays.total u).congr
  filter_upwards with y
  simp only [F,G,Outside.base,Outside.wave,Outer.pulse,Outer.drive,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem periodic (q : Probe a) (v : Outside.Modes n) (j : J) (y : Y) :
    Outside.base L.z (duration L) v j (localize q y) =
    Outside.base L.z (duration L) v j (q.shift + q.radius^2*y.1,posn q y) := by
  have u := Outside.close_add q.close (q.radius • y.2)
  have b : posn q y - (localize q y).2 ∈ Outer.periods angles :=
    Outside.equivalent.mpr ⟨u.2,by rw [show Outside.foot (posn q y) =
      Outside.foot (localize q y).2 from u.1,sub_self,neg_zero]⟩
  have g := (Outside.wave_spec L.z (duration L) v j).1.period _ b (localize q y)
  rw [add_sub_cancel] at g
  exact congrArg (_ * ·) g.symm

end Ricci5.Impulse
