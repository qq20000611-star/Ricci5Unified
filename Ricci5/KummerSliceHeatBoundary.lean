import Ricci5.KummerSliceHeatInvariant

/-! # Finite-rank tuning on the common symmetry sector, with arbitrary target values -/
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

variable [CompactSpace X] [T2Space X] {G : Type*} [Group G] [Fintype G]
  {A : G → Module.End ℝ (Section X J)}
  {drive : P →ₗ[ℝ] Section X J} {read : Section X J →ₗ[ℝ] P}

theorem boundary (g : LinearFeedback S R) (e : Coherent S) (k : Fraction α) (t : 0 < T)
    (a : Equivariant S R A) (p : Cover.Forcing S f₁) (m : f₁ ∈ invariant A)
    (b : ∀ d, Cover.Forcing S (drive d)) (n : ∀ d, drive d ∈ invariant A)
    (rigid : ∀ d v, v ∈ invariant A → Equation S R (drive d) v → read v = 0 → d = 0)
    (y : P) : ∃ d v, v ∈ invariant A ∧ Equation S R (f₁ + drive d) v ∧ read v = y := by
  have s (f) (h : Cover.Forcing S f) (j : f ∈ invariant A) :
      ∃ v ∈ invariant A, Equation S R f v := by
    obtain ⟨v,l⟩ := Equation.solve g.toFeedback k t e h
    exact a.average g t l j
  exact tune g t (s _ p m) (fun d => s _ (b d) (n d)) rigid y

theorem parabolic {D : Parabolic X J T α} (g : LinearFeedback D.atlas R)
    (e : D.Compatible) (k : Fraction α) (t : 0 < T) (a : Equivariant D.atlas R A)
    (p : D.Source f₁) (m : f₁ ∈ invariant A)
    (b : ∀ d, D.Source (drive d)) (n : ∀ d, drive d ∈ invariant A)
    (rigid : ∀ d v, v ∈ invariant A → (∀ x, v (0,x) = 0) →
      D.Solves (drive d + R v) v → read v = 0 → d = 0)
    (y : P) : ∃ d v, v ∈ invariant A ∧ (∀ x, v (0,x) = 0) ∧
      D.Solves (f₁ + drive d + R v) v ∧ read v = y := by
  obtain ⟨d,v,j,h,l⟩ := boundary g (D.coherent e) k t a (D.forcing p) m
    (fun d => D.forcing (b d)) n (fun d v j q => rigid d v j q.zero
    (D.from_atlas q.solution q.strong k)) y
  exact ⟨d,v,j,h.zero,D.from_atlas h.solution h.strong k,l⟩

end Ricci5.SliceHeat
