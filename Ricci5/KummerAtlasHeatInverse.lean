import Ricci5.KummerAtlasHeatParabolic

/-! # Classical existence for compatible positive systems in their original coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

variable {a b : Frame X J} {p : ℝ × X} {u : Section X J}

namespace Parabolic
variable [Fintype J] (D : Parabolic X J T α) {f v : Section X J}

def RegularSection (v : Section X J) :=
  ∀ a ∈ D.frames, ∀ p ∈ zone T X, p ∈ a.map.source → StrongAt T α a v p

structure Solves (f v : Section X J) : Prop where
  regular : D.RegularSection v
  equation : ∀ a ∈ D.frames, ∀ p ∈ zone T X, p ∈ a.map.source → a.op T v p = f p

omit [Fintype J] in
theorem classical (h : D.RegularSection v) (i : a ∈ D.frames)
    (x : p ∈ zone T X) (r : p ∈ a.map.source) : At T a v p :=
  fun d => mem_of_mem_nhdsWithin (a.time.mpr x) (h a i p x r d).smooth

theorem from_atlas (g : Solution D.atlas f v) (h : Strong D.atlas v) (k : Fraction α) :
    D.Solves f v := by
  let L := ContinuousLinearEquiv.refl ℝ E
  constructor
  · intro a i p j b
    exact a.strong_back L k (h _ (D.adjusted L i) _ j ((a.source_adjust L).mpr b))
  intro a i p j b
  have r := (a.source_adjust L).mpr b
  have e := g.classical _ (D.adjusted L i) _ j r
  rw [←a.op_adjust L ((a.at_adjust L).mp e)]
  exact g.equation _ (D.adjusted L i) _ j r

theorem inverse [CompactSpace X] [T2Space X] (e : D.Compatible)
    (k : Fraction α) (t : 0 < T) (r : D.Source f) :
    ∃ u : Section X J, (∀ x, u (0,x) = 0) ∧ D.Solves f u := by
  obtain ⟨v,g,h⟩ := schauder (D.coherent e) k t (D.forcing r)
  exact ⟨v,g.zero,D.from_atlas g h k⟩

omit [Fintype J] in
theorem add_regular (t : 0 < T) (a : D.RegularSection u) (b : D.RegularSection v) :
    D.RegularSection (u+v) := by
  intro c i p j h d
  rw [Frame.view_add]
  exact (a c i p j h d).add (b c i p j h d) t

theorem add (t : 0 < T) {g : Section X J} (a : D.Solves f u) (b : D.Solves g v) :
    D.Solves (f+g) (u+v) := by
  refine ⟨D.add_regular t a.regular b.regular,?_⟩
  intro c i p j h
  rw [Frame.op_add t j (D.classical a.regular i j h) (D.classical b.regular i j h),
    a.equation c i p j h,b.equation c i p j h,Pi.add_apply]

end Parabolic

end Ricci5.AtlasHeat
