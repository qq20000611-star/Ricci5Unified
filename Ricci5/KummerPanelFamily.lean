import Ricci5.KummerPanelProblem

/-! # Normalizing a putative failure of the projected weighted estimate -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

open Weighted Cylinder
variable {K : Type} {a : Scope i K}

variable {L : ∀ i : Stage s, Scope i K} {p : Ultrafilter ℕ}

def family (L : ∀ i : Stage s, Scope i K) (n : ℕ) :=
  fun i => (L i).problem n

structure Archive (L : ∀ i : Stage s, Scope i K) (p : Ultrafilter ℕ) (n : ℕ) where
  index : ℕ → Stage s
  U : ℕ → Tensor
  F : ℕ → Tensor
  coeff : ℕ → Modes n
  error : ℕ → ℝ
  approach : Tendsto (fun j => (index j).size) p (𝓝 0)
  decay : Tendsto error p (𝓝 0)
  nn : ∀ j, 0 ≤ error j
  regular : ∀ j, RegularField (index j).T s.p.α (U j)
  rates : ∀ j, (L (index j)).measures (F j) (error j)
  cost : ∀ j, ‖coeff j‖ ≤ 1
  estimate : ∀ j, (L (index j)).bound (U j) 1

/-- A solution sequence carries the equation in addition to all the chart estimates. -/
structure Series (L : ∀ i : Stage s, Scope i K) (p : Ultrafilter ℕ) (n : ℕ)
    extends Archive L p n where
  source : ∀ j, (index j).Source (F j)
  reply : ∀ j, (index j).Reply (F j) (coeff j) (U j)

theorem Series.data (w : Series L p n) (j : ℕ) :
    (L (w.index j)).data (w.F j) (w.error j) := ⟨w.source j,w.rates j⟩

abbrev Seq (L : ∀ i : Stage s, Scope i K) (p : Ultrafilter ℕ) (n : ℕ) :=
  (Weighted.Problem.family (family L n)).Sequence p

namespace Seq
variable (w : Seq L p n)

def forcing (j : ℕ) : Tensor := (w.equation j).choose

def series : Series L p n where
  index := w.index
  U j := (w.field j).2
  F := w.forcing
  coeff j := (w.field j).1
  error := w.error
  approach := w.approach
  decay := w.decay
  nn := w.nn
  regular j := ((L (w.index j)).answered (w.equation j).choose_spec.1 (w.equation j).choose_spec.2).regular
  reply j := (L (w.index j)).answered (w.equation j).choose_spec.1 (w.equation j).choose_spec.2
  rates j := (w.equation j).choose_spec.1.2
  source j := (w.equation j).choose_spec.1.1
  cost j := (w.estimate j).1
  estimate j := (w.estimate j).2

end Seq

end Stage

end Ricci5.Panel
