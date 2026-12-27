import Ricci5.KummerRescalingMeasured
import Ricci5.KummerRescalingProbe
import Ricci5.KummerReservoirCompact

/-! # Comparing two centers at the same amplitude but with different phase functions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

structure Pair (w : Batch (L:=L) e p n) (B : ℕ → Stage L) : Prop where
  same : ∀ i, (B i).l = (w.index i).l
  before : ∀ i, (B i).T ≤ (w.index i).T

namespace Pair
variable (k : Pair w B)
include k

theorem small : Tendsto (fun i => (B i).l) p (𝓝[>] 0) :=
  w.small.congr (fun i => (k.same i).symm)

theorem time {i : ℕ} {t : ℝ} (m : t ∈ Icc 0 (B i).T) :
    t ∈ Icc 0 (w.index i).T := ⟨m.1,m.2.trans (k.before i)⟩

theorem inner : ∀ᶠ i in p, ∀ f : Focus (B i), 4*f.mass ≤ f.extent := by
  have d := ((L.price_zero (d:=1/2) (by norm_num) 1).comp k.small).const_mul 2
  rw [mul_zero] at d
  filter_upwards [d.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i a f
  linarith [f.mass_root,(div_le_iff₀ f.long).mp (f.root_bound.trans a)]

def move (k : Pair w B) (f : Focus (B i)) : Focus (w.index i) :=
  ⟨f.t,f.u,k.time f.time⟩

theorem transfer (f : Focus (B i)) :
    f.mass/4 ≤ (k.move f).mass ∧ (k.move f).mass ≤ 4*f.mass := by
  have a := f.comparable
  rw [k.same i] at a
  have b := (k.move f).comparable
  rw [show (k.move f).pin = f.pin from rfl] at b
  constructor <;> linarith

def view (w : Batch (L:=L) e p n) (A : ∀ i, RingAt (B i)) (b : Bool) (j : J) (i : ℕ) (y : Y) :=
  factor b (Optics.radius (A i)) * (Optics.chart c (A i)).view (quantity w.toArchive b i) j y

end Pair

end Ricci5.Convey
