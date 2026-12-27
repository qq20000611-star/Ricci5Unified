import Ricci5.KummerB2Geometry

/-! # Restricting the whole marked parameter system to small resolution scales -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m : ℕ} {Ω ι : Type*} {R : ℝ}
    {U U' : Region Ω m} {a : Ω → ℝ}

open Classical in
def Region.below (U : Region Ω m) (a : Ω → ℝ) (ε : ℝ) : Region Ω m where
  dom w := if a w < ε then U.dom w else ∅
  opens w := by split; exact U.opens w; exact isOpen_empty
  convex w := by split; exact U.convex w; exact convex_empty

@[simp] theorem Region.mem_below {w p ε} :
    p ∈ (U.below a ε).dom w ↔ a w < ε ∧ p ∈ U.dom w := by
  simp only [Region.below]
  split <;> simp_all

theorem Region.below_subset (U : Region Ω m) (a : Ω → ℝ) (ε : ℝ) (w) :
    (U.below a ε).dom w ⊆ U.dom w := fun _ h => (Region.mem_below.mp h).2

theorem Mixed.restrict {f : Field Ω m ι} (d : Mixed U R f)
    (e : ∀ w, U'.dom w ⊆ U.dom w) : Mixed U' R f := by
  apply Raw.mixed
  refine ⟨fun w i z hz => d.joint w i z ⟨e w hz.1,hz.2⟩,?_⟩
  intro l
  let j : U'.Pt × ι → U.Pt × ι := fun t => (⟨t.1.w,t.1.p,e _ t.1.mem⟩,t.2)
  exact Uniform.comp (d.parameters l).values j

variable {Λ V : Type*} [AddCommGroup V] [Module ℝ V] {A : Atlas Λ ι V}
namespace Marking
variable {M : Marking A Ω m} {Y : Type*} [MeasurableSpace Y] {ρ : Radii a M.s}
  {P : M.Volumes U ρ Y}

theorem Inputs.restrict (h : M.Inputs U a) (e : ∀ w, U'.dom w ⊆ U.dom w) : M.Inputs U' a :=
  ⟨⟨fun i j => (h.metric.1 i j).restrict e,fun i j => (h.metric.2 i j).restrict e⟩,
    fun l i j => Mixed.restrict (h.rate l i j) e⟩

def Volumes.restrict (P : M.Volumes U ρ Y) (e : ∀ w, U'.dom w ⊆ U.dom w) :
    M.Volumes U' ρ Y where
  site := P.site
  μ := P.μ
  finite := P.finite
  data w _ hp := P.data _ _ (e w hp)
  lower := P.lower
  upper := P.upper
  shell := P.shell
  low := P.low
  up := P.up
  nn := P.nn
  mass w _ hp := P.mass _ _ (e w hp)
  measurable := P.measurable
  volume w _ hp := P.volume _ _ (e w hp)

def Geometry.restrict [TopologicalSpace Y] (Q : Geometry P) (e : ∀ w, U'.dom w ⊆ U.dom w) :
    Geometry (P.restrict e) where
  cover := Q.cover
  metric w i k x h u _ b := Q.metric w i k x h u _ (e w b)
  form := Q.form
  volume w _ hp := Q.volume _ _ (e w hp)
  onto := Q.onto
  separate := Q.separate

end Marking
end Ricci5.Kummer.AxialGauge
