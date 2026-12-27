import Ricci5.KummerShelterValid
import Ricci5.KummerDivisionNeighborhood

/-! # The normalized shell as a smooth family with a removable area parameter -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

abbrev Point := ℝ × Stroke × C2
abbrev Label := Point × ℝ

def cell (l : Label) := modelAt l.1.1 l.2
def data (l : Label) := l.1.2.1
def location (l : Label) := l.1.2.2

def Allowed (p : Point) := Band p.2.1.value ∧ 0 < flatNorm p.2.2

variable {l : Label}

omit [FlatShape] in
theorem Allowed.open_at {w : Point} (m : Allowed w) :
    ∀ᶠ p in 𝓝 w, Allowed p := by
  have g : ContinuousAt (fun p : Point => flatNorm p.2.2) w := by
    unfold flatNorm; fun_prop
  exact (continuousAt_snd.fst.fst.tendsto.eventually m.1.nearby).and (g.eventually (lt_mem_nhds m.2))

theorem germ (m : Allowed l.1) : Gain.Germ cell data location l := by
  refine ⟨?_,contDiffAt_fst.snd.fst,contDiffAt_fst.snd.snd,valid m.1 m.2 _ _⟩
  exact Gain.change (family m.1 m.2 l.1.1 l.2)
    (g:=fun z : Label => (z.1.1,z.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl

theorem ready (m : Allowed l.1) : Gain.Quiet cell data location Canvas.frame l := by
  filter_upwards [continuousAt_fst.tendsto.eventually m.open_at] with p g
  exact ⟨valid g.1 g.2 _ _,still g.1 g.2 _ _⟩

end Ricci5.Shelter
