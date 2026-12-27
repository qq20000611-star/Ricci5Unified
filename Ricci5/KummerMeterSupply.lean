import Ricci5.KummerMeterArchive
import Ricci5.KummerInsertOuter
import Ricci5.KummerCaptureLinear
import Ricci5.KummerParcelPair

/-! # Source estimates for two different powers on the same physical sequence -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
variable {V₀ : ℕ → Tensor} {η : ℕ → ℝ} {e : 0 ≤ c+1}
open Weighted (region)

variable (run : Parcel.Run L c p)
def raised : Parcel.Run L (c+300) p where
  nn := by linarith only [run.nn]
  heavy := by linarith only [run.heavy]
  index := run.index
  state := 0
  approach := run.approach
  mem i := Offset.zero _ _ _ (run.pos i).le

theorem regular : ∀ᶠ i in p, ProductAtlas.Forcing (run.index i).T L.p.α (run.force i) := by
  filter_upwards [run.small.eventually (Pond.prepared L),
    run.small.eventually (Safety.safe run.heavy run.nn)] with i a b
  exact Rhythm.local_source a b (run.index i) rfl (run.index i).phase (run.mem i)

theorem variation : ∀ᶠ i in p, ProductAtlas.Forcing (run.index i).T L.p.α (run.change i) := by
  filter_upwards [regular run,regular run.idle] with i f g using TestZone.sub_forcing f g

variable (w : Optics.GroupData (L:=L) e p 0)
    (q : Record w.index e p V₀)

theorem eligible (f : ∀ᶠ i in p, ProductAtlas.Forcing (w.index i).T L.p.α (V₀ i)) :
    Capture.Admits (archive w q) := by
  filter_upwards [q.present,f] with i m h
  rw [m.2] at h
  have k := Outside.source_scale h (q.error i)⁻¹
  rw [inv_smul_smul₀ m.1.ne'] at k
  exact k

include q in
theorem reads (f : ∀ᶠ i in p, ProductAtlas.Forcing (w.index i).T L.p.α (V₀ i)) :
    Insert.Small w (Capture.sends w V₀) := by
  intro T σ δ θ g z r m i₀ j
  have k : Rescaling.Anchor (archive w q) T σ δ θ g z r :=
    ⟨m.pos,m.timed,m.positive,m.scale,m.cost⟩
  exact Capture.normalized k (eligible w q f) q.decay (V:=V₀)
    (q.present.mono fun _ h => h.2) i₀ j

theorem normal (f : ProductAtlas.Forcing a.T L.p.α V) (r : ℝ) :
    ProductAtlas.Forcing a.T L.p.α (r⁻¹ • V) := Outside.source_scale f _

end Ricci5.Meter
