import Ricci5.KummerSliceHeatControl

/-! # The solution relation for a linear equation with moment feedback -/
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

structure Equation (S : Atlas X J T α) (R : Section X J → Section X J)
    (f v : Section X J) : Prop where
  strong : Strong S v
  zero : ∀ x, v (0,x) = 0
  solves : ∀ a ∈ S.frames, ∀ p ∈ zone T X, p ∈ a.map.source →
    a.op T v p = f p + R v p

omit [Fintype J] in
theorem classical (h : Strong S v) (m : a ∈ S.frames) (j : p ∈ zone T X) (b : p ∈ a.map.source) :
    At T a v p := fun d => mem_of_mem_nhdsWithin (a.time.mpr j) (h a m p j b d).smooth

theorem Equation.solution (h : Equation S R f₁ v) : Solution S (f₁ + R v) v :=
  ⟨h.zero,fun _ x _ m u => classical h.strong x m u,h.solves⟩

theorem Equation.add (h : Equation S R f₁ v) (l : Equation S R f₂ v')
    (g : LinearFeedback S R) (t : 0 < T) : Equation S R (f₁+f₂) (v+v') := by
  refine ⟨strong_add t h.strong l.strong,fun x => by simp [h.zero,l.zero],?_⟩
  intro a j p d b
  rw [Frame.op_add t d (classical h.strong j d b) (classical l.strong j d b),
    h.solves _ j _ d b,l.solves _ j _ d b,g.add t h.strong l.strong d,Pi.add_apply,Pi.add_apply]
  abel

theorem Equation.smul (h : Equation S R f₁ v) (g : LinearFeedback S R) (t : 0 < T) (r : ℝ) :
    Equation S R (r • f₁) (r • v) := by
  refine ⟨strong_scale t h.strong _,fun x => by simp [h.zero],?_⟩
  intro a j p d b
  rw [op_scale t d v (classical h.strong j d b),h.solves _ j _ d b,
    g.scale _ h.strong _ d,Pi.smul_apply,Pi.smul_apply,smul_add]

theorem Equation.solve [CompactSpace X] [T2Space X] (h : Feedback S R) (k : Fraction α)
    (t : 0 < T) (e : Coherent S) (b : Cover.Forcing S f₁) : ∃ u, Equation S R f₁ u := by
  obtain ⟨u,q,w⟩ := exists_solution h k t e b
  exact ⟨u,w,q.zero,q.equation⟩

end Ricci5.SliceHeat
