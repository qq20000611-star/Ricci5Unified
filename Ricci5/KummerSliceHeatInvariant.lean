import Ricci5.KummerSliceHeatTune

/-! # Symmetry projection for the controlled zero-initial-value system -/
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

variable {G : Type*} [Group G] {A : G → Module.End ℝ (Section X J)}

def invariant (A : G → Module.End ℝ (Section X J)) : Submodule ℝ (Section X J) where
  carrier := {v | ∀ g, A g v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {_ _} h l g => by rw [map_add,h g,l g]
  smul_mem' := fun r _ h g => by rw [map_smul,h g]

structure Equivariant (S : Atlas X J T α) (R : Section X J → Section X J)
    (A : G → Module.End ℝ (Section X J)) : Prop where
  compose : ∀ g h u, A g (A h u) = A (g*h) u
  preserve : ∀ {v f}, Equation S R f v → ∀ g, Equation S R (A g f) (A g v)

variable [Fintype G]

theorem Equivariant.average (a : Equivariant S R A) (g : LinearFeedback S R) (t : 0 < T)
    (h : Equation S R f₁ v) (m : f₁ ∈ invariant A) : ∃ w ∈ invariant A, Equation S R f₁ w := by
  let r := (Fintype.card G : ℝ)⁻¹
  refine ⟨r • (∑ j, A j v),?_,?_⟩
  · intro j
    rw [map_smul,map_sum]
    exact congrArg (r • ·) (Fintype.sum_equiv (Equiv.mulLeft j)
      (fun k => A j (A k v)) (fun k => A k v) (fun k => a.compose j k v))
  have e (s : Finset G) : Equation S R (∑ _ ∈ s, f₁) (∑ j ∈ s, A j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h.smul g t 0
    | insert j s q ih =>
      rw [Finset.sum_insert q,Finset.sum_insert q]
      have w := a.preserve h j
      rw [show A j f₁ = f₁ from m j] at w
      exact w.add ih g t
  have w := (e Finset.univ).smul g t r
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,show r * (Fintype.card G : ℝ) = 1 from inv_mul_cancel₀ (by positivity),one_smul] at w
  exact w

end Ricci5.SliceHeat
