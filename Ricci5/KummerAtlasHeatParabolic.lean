import Ricci5.KummerAtlasHeatReframe

/-! # Construction of normalized frames from pointwise ellipticity alone -/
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

structure Parabolic (X J : Type*) [TopologicalSpace X] (T α : ℝ) where
  frames : Set (Frame X J)
  regular : ∀ a ∈ frames, ∀ z ∈ a.map.target, z ∈ slab T → Regular T α a.q z
  smooth : ∀ a ∈ frames, ∀ b ∈ frames, ∀ x ∈ a.chart.target, a.chart.symm x ∈ b.chart.source →
    ContDiffAt ℝ ∞ (a.between b) x ∧ ∀ c d, ContDiffAt ℝ ∞ (a.matrix b c d) x
  covers : ∀ x, ∃ a ∈ frames, x ∈ a.chart.source
  positive : ∀ a ∈ frames, ∀ z ∈ a.map.target, z ∈ slab T →
    Positive (Kummer.AxisChart.mat a.q.A z)

namespace Parabolic
variable (D : Parabolic X J T α)

def atlas : Atlas X J T α where
  frames := {a | ∃ b ∈ D.frames, ∃ L : BasisChange, b.adjust L = a}
  regular := by
    rintro _ ⟨a,g,L,rfl⟩ z h t
    exact Coeff.regular L (D.regular _ g _ ((a.target_adjust L).mp h) t)
  smooth := by
    rintro _ ⟨a,g,L,rfl⟩ _ ⟨b,m,R,rfl⟩ x h j
    have f : L.symm x ∈ a.chart.target := h.2
    have w : a.chart.symm (L.symm x) ∈ b.chart.source := j.1
    obtain ⟨u,v⟩ := D.smooth _ g _ m _ f w
    exact ⟨R.contDiff.contDiffAt.comp _ (u.comp _ L.symm.contDiff.contDiffAt),
      fun d e => (v d e).comp _ L.symm.contDiff.contDiffAt⟩
  normal := by
    intro p m
    obtain ⟨a,r,j⟩ := D.covers p.2
    have g := a.source.mpr j
    obtain ⟨L,c⟩ := normalize (D.positive _ r _ (a.map.map_source g) (a.time.mpr m))
    refine ⟨a.adjust L,⟨a,r,L,rfl⟩,(a.source_adjust L).mpr g,fun i l => ?_⟩
    rw [Coeff.excess,Frame.map_adjust]
    change (a.q.transform L).A i l _ - _ = 0
    simp only [Coeff.transform,change_inv]
    exact sub_eq_zero.mpr (c i l)

def Compatible [Fintype J] :=
  ∀ a ∈ D.frames, ∀ b ∈ D.frames, ∀ p ∈ zone T X, p ∈ a.map.source → p ∈ b.map.source →
    ∀ u, At T a u p → a.op T u p = b.op T u p

def Source :=
  fun f : Section X J => ∀ a ∈ D.frames, ∀ z ∈ a.map.target, z ∈ slab T →
    ∀ d, Local T α (a.view f d) z

theorem forcing (h : D.Source u) : Cover.Forcing D.atlas u := by
  rintro _ ⟨a,m,L,rfl⟩ z j l d
  exact (h _ m _ ((a.target_adjust L).mp j) l d).comp (g:=L.symm) L.symm.contDiff.contDiffAt

theorem adjusted (L : BasisChange) (h : a ∈ D.frames) : a.adjust L ∈ D.atlas.frames :=
  ⟨a,h,L,rfl⟩

theorem coherent [Fintype J] (h : D.Compatible) : Coherent D.atlas := by
  rintro _ ⟨a,m,L,rfl⟩ _ ⟨b,n,R,rfl⟩ p j x y u q
  have e := (a.at_adjust L).mp q
  have w := At.transfer (D.adjusted R n) (D.adjusted L m) y x q
  rw [a.op_adjust L e,b.op_adjust R ((b.at_adjust R).mp w)]
  exact h _ m _ n _ j ((a.source_adjust L).mp x) ((b.source_adjust R).mp y) _ e

end Parabolic

end Ricci5.AtlasHeat
