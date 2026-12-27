import Ricci5.KummerSpokeCut

/-! # Matching with the small Cartesian phase on every regular end -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spoke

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
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

open AxialFamily (fits)
open Outside (Above)
variable {b₀ : Tip}
def label (Q : Probe a) (q : C2) (z : Y) : Bearing.Point :=
  (Q.radius^2/AxialFamily.patch,scaled Q z,plane q z)

theorem sound {r b : ℝ} (k : 0 < flatNorm q) (t : 0 < r) (h : Mark.Band o)
    (d : 0 < b) (l : 128*Mark.scale ((r^2*b) • o) < flatNorm (r • q)) :
    (Bearing.sheet (r^2/AxialFamily.patch) b).Sound o q := by
  have g := Bearing.matches_raw h t d l AxialFamily.patch
  refine ⟨Gain.regular (K:=fun z : ℝ × ℝ => Bearing.sheet z.1 z.2)
    (e:=(r^2/AxialFamily.patch,b)) (Bearing.family k _ _ o),?_,?_⟩
  · rw [g.metric.self_of_nhds]
    have u := h.rescale (mul_pos (sq_pos_of_pos t) d)
    exact (Shelter.actual_sound u ((mul_pos (by norm_num) u.scale_pos).trans l) _).positive
  filter_upwards [g.metric] with p e
  rw [e]
  exact Collar.symmetric _ _ _

theorem actual (Q : Probe a) (m : z ∈ Convey.Zone) :
    (Q.radius^2 * small Q) • (scaled Q z).value = (atPoint Q m).spin := by
  rw [(related Q z).val,Dial.Annulus.physical,Dial.read_value (Dial.Annulus.maps Q m.1)]
  rfl

theorem test (e : L.p.m = 1000) (m : z ∈ Convey.Zone) (d : Beyond Q)
    (h : Portal.Active a U V) (f : Above Q.x b₀ (Q.radius • q))
    (n : 0 < flatNorm (plane q z)) (u : flatNorm (Q.radius • plane q z) < coreRadius^2) :
    Portal.Test (Reduction.outer.input (label Q q z,small Q))
      ((Canvas.sample (component U) (time Q z,place Q z)).dilate Q.radius)
      (Q.radius^2 • live (component V) (time Q z,place Q z)) := by
  have a₁ := Dial.Annulus.axis Q f z
  have k := Q.valid.clear m.2.le
  obtain ⟨v,g⟩ := a₁.stem k u
  have o := h.punctured g (Dial.Annulus.maps Q m.1)
  have l : 128 * Mark.scale ((Q.radius^2*small Q) • (scaled Q z).value) <
      flatNorm (Q.radius • plane q z) := by
    rw [actual Q m]
    exact (away e m d).trans_le (distance m a₁)
  have b : Mark.Band (scaled Q z).value := by
    have j := (atPoint Q m).band.rescale (inv_pos.mpr (mul_pos (sq_pos_of_pos Q.positive) (tiny Q)))
    rw [←actual Q m,inv_smul_smul₀ (mul_pos (sq_pos_of_pos Q.positive) (tiny Q)).ne'] at j
    exact j
  exact o.test h k (Dial.Annulus.maps Q m.1) (sound n Q.positive b (tiny Q) l)
    (Bearing.matches_raw b Q.positive (tiny Q) l _) (related Q z) rfl

end Ricci5.Spoke
