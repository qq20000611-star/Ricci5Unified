import Ricci5.KummerPunctureRegular

/-! # Classical heat regularity at interior points of any translated time window -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

theorem inside (e : z.1 ∈ Ioo 0 T) : slab T ∈ 𝓝 z :=
  continuousAt_fst (Icc_mem_nhds e.1 e.2)

theorem tempo_eq (e : z.1 ∈ Ioo 0 T) : tempo F z = rate T F z :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds e.1 e.2)).symm

theorem regular (k : Fraction α) (e : z.1 ∈ Ioo 0 T) (h : Second T α F z) :
    Regular F z := by
  have g := h.smooth.self_of_nhdsWithin (show z ∈ slab T from Ioo_subset_Icc_self e)
  refine ⟨g.space,g.time.differentiableAt (Icc_mem_nhds e.1 e.2),
    (h.value.zero.cont k).continuousAt (inside e),?_,
    fun i => ((h.value.one i).cont k).continuousAt (inside e),
    fun i j => (((h.space j).one i).cont k).continuousAt (inside e)⟩
  apply ((h.time.cont k).continuousAt (inside e)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds e)] with y b
  exact tempo_eq b

def mark (z : Y) : Y := (1/2,z.2)
def bias (z : Y) := z.1 - 1/2
def window (z : Y) (F : Field) := F ∘ slide (bias z)

@[simp] theorem middle (z : Y) : slide (bias z) (mark z) = z := by
  simp [slide,mark,bias]

theorem marked (z : Y) : (mark z).1 ∈ Ioo (0:ℝ) 1 := by norm_num [mark]
theorem in_slab (z : Y) : mark z ∈ slab 1 := Ioo_subset_Icc_self (marked z)

theorem at_window (z : Y) (F : Field) :
    heat 1 (window z F) (mark z) = deficit F z := by
  simp only [Cylinder.heat,window,←tempo_eq (marked z),slide_first,slide_rate,Function.comp_apply,middle,deficit]

theorem undo (k : Fraction α) (h : Second 1 α (window z F) (mark z)) : Regular F z := by
  have b := Regular.undo (regular k (marked z) h)
  rwa [middle] at b

end Ricci5.Puncture
