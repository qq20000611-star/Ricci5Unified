import Ricci5.KummerSliceHeatEquation

/-! # Exact finite observation constraints for linear parabolic problems in invariant subspaces -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {X J : Type} [TopologicalSpace X] [Fintype J] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

variable {v v' f₁ f₂ : Section X J} {R : Section X J → Section X J} {r : ℝ}
  {P : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]

variable {drive : P →ₗ[ℝ] Section X J} {read : Section X J →ₗ[ℝ] P}
  {D : Submodule ℝ (Section X J)}

theorem tune (g : LinearFeedback S R) (t : 0 < T)
    (part : ∃ v ∈ D, Equation S R f₁ v)
    (controls : ∀ d, ∃ v ∈ D, Equation S R (drive d) v)
    (rigid : ∀ d v, v ∈ D → Equation S R (drive d) v → read v = 0 → d = 0)
    (y : P) :
    ∃ d v, v ∈ D ∧ Equation S R (f₁ + drive d) v ∧ read v = y := by
  obtain ⟨v,m,h⟩ := part
  obtain ⟨L,q,_,s⟩ := adjust read (P:=fun d v => v ∈ D ∧ Equation S R (drive d) v)
    (fun a b => ⟨D.add_mem a.1 b.1,by rw [map_add]; exact a.2.add b.2 g t⟩)
    (fun a r => ⟨D.smul_mem r a.1,by rw [map_smul]; exact a.2.smul g t r⟩)
    controls (fun d v l => rigid d v l.1 l.2)
  obtain ⟨d,e⟩ := s (y-read v)
  refine ⟨d,v+L d,D.add_mem m (q d).1,h.add (q d).2 g t,?_⟩
  rw [map_add,show read (L d) = y-read v from e,add_sub_cancel]

theorem constrained [CompactSpace X] [T2Space X] (g : LinearFeedback S R)
    (k : Fraction α) (t : 0 < T) (e : Coherent S)
    (p : Cover.Forcing S f₁) (b : ∀ d, Cover.Forcing S (drive d))
    (rigid : ∀ d v, Equation S R (drive d) v → read v = 0 → d = 0)
    (y : P) : ∃ d v, Equation S R (f₁ + drive d) v ∧ read v = y := by
  have s (f) (h : Cover.Forcing S f) : ∃ v ∈ (⊤ : Submodule ℝ (Section X J)), Equation S R f v := by
    obtain ⟨v,j⟩ := Equation.solve g.toFeedback k t e h
    exact ⟨v,Submodule.mem_top,j⟩
  obtain ⟨d,v,_,h,j⟩ := tune g t (s _ p) (fun d => s _ (b d)) (fun d v _ => rigid d v) y
  exact ⟨d,v,h,j⟩

end Ricci5.SliceHeat
