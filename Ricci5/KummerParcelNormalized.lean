import Ricci5.KummerParcelSpot

/-! # Joint Hölder compactness in the normalization of the nonlinear source -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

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

open Tracking
open Spatial (unit)
variable {T α : ℝ} {D : ℕ → J → Field}

namespace Run
variable (w : Run L c p) (A : ∀ i, RingAt (w.index i))

def wave (i : ℕ) := profile c (A i) (w.state i)
def tensor (i : ℕ) := load (A i) (w.force i)
def amplitude (i : ℕ) := amp c (A i)

theorem amplitude_pos (i : ℕ) : 0 < w.amplitude A i := positive _ _

omit [FlatShape] in
theorem zone (d : z ∈ Convey.Zone) : ∀ᶠ v in joint (p : Filter ℕ) 1 z, v.2 ∈ Convey.Zone := by
  have s : Tendsto (Prod.snd : ℕ × Y → Y) (joint (p : Filter ℕ) 1 z) (𝓝[slab 1] z) := joint_snd
  exact s.eventually (show ∀ᶠ y in 𝓝[slab 1] z, y ∈ Convey.Zone from Convey.window.near z d)

theorem state_track (d : z ∈ Convey.Zone) (g : ∀ i, ratio (A i) = r) :
    ∃ b, Track p 1 L.p.α (w.wave A) z b := by
  let F (i : ℕ) := (Optics.chart c (A i)).view (w.unit i)
  have m : ∀ j, JetBound p 1 L.p.α (fun i => F i j) z :=
    Optics.uniform w.archive A d.1 d.2.le
  obtain ⟨b,h⟩ := samples m L.p.holder d.1
  refine ⟨_,(h.comp (dilates r).contDiffAt).congr ?_ rfl⟩
  have a : ∀ᶠ v in joint (p : Filter ℕ) 1 z, ∀ j, Smooth 1 (F v.1 j) v.2 :=
    eventually_all.mpr (fun j => (m j).smooth)
  filter_upwards [zone (p:=p) d,a,joint_fst.eventually w.active] with v j k m₁
  have f := unit_view (view (A v.1) c (w.state v.1)) (Parcel.pos _ _) (w.pos v.1)
  have l := observed k (smooth _ m₁.regular j.1 j.2.le) f
  rw [l,twice,←g v.1,scaled]
  rfl

end Run

end Ricci5.Parcel
