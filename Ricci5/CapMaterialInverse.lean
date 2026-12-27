import Ricci5.CapPhysicalInverse
import Ricci5.EguchiHansonMaterialShells

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On each axial box the multiplier relation is deduced by testing
a local material PDE. The shell representatives carry pointwise size
and coefficient information, with no multiplier identity as an input. -/
noncomputable section
open Set Filter Topology
open Ricci5.EguchiHanson.Link.ShellTests
open Ricci5.EguchiHanson.Link Ricci5.PeriodMoments.Material
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Ricci5.Kummer.CapHeat.StripNorms
open Ricci5.CapMoments Ricci5.PeriodMoments
variable {D : ℕ → Type*} {P : ∀ n, D n → Type*} (a : StripNorms D P)

structure MaterialBoxes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h1 : (0:ℝ)<1) (e : DyadicError) (α C H : ℝ) where
  index : ∀ n, D n → Type
  domain : ∀ n d, index n d → Set AxialPoint
  field : ∀ n d, index n d → AxialPoint → Ricci5.PeriodMoments.Coeff
  controls : ∀ n d B, 0≤B → (∀ i, BoxBound (domain n d i) α (field n d i) B) → a.Λ n d≤B
  data : ∀ n d i, Shells h1 (domain n d i) α C H (a.X n d) (a.Y n d) e n
  realize : ∀ n d i, ∀ x∈domain n d i,
    ∃ s : Slice E (chartVol (e.positive n)) (field n d i x), (data n d i).Models x s

def MaterialBoxes.physical {h1 : (0:ℝ)<1} {e : DyadicError} {α C H : ℝ}
    (p : a.MaterialBoxes E h1 e α C H) : a.PhysicalBoxes h1 e α C H where
  index := p.index
  domain := p.domain
  field := p.field
  controls := p.controls
  moment n d i := (p.data n d i).box (p.realize n d i)

end Ricci5.Kummer.CapHeat.StripNorms

namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.Kummer.CapHeat Ricci5.CapMoments

variable {X Y V : ℕ → Type*}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]
    {T L : ℕ → ℝ} {α : ℝ}

variable (a : Systems T L α X Y) (obs : Observations T L α X)

theorem material_uniform_inverse {h1 : (0:ℝ)<1} {e : DyadicError} {S C H : ℝ}
    (jets : ∀ n, (a n).JetEstimates (V n))
    (hs : 0<S) (hc : 0≤C) (hh : 0≤H)
    (sch : (norms a obs).LocalSchauder S)
    (boxes : (norms a obs).MaterialBoxes E h1 e α C H)
    (compactness : (norms a obs).Extraction) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N,
      ∃ (W : Y n →L[ℝ] X n) (R : Y n →L[ℝ] Space (T n) (L n) α),
        ∀ f, (a n).Solves f (W f) (R f) ∧
          (∀ w v, (a n).Solves f w v → w=W f ∧ v=R f) ∧
          ‖W f‖+obs.weight n (R f)≤B*‖f‖ ∧
          obs.weight n (R f)≤projectionConstant e (3*cost C) (2/mass h1) (36*mass h1*H)*(‖f‖+e.error n*‖W f‖) := by
  exact physical_uniform_inverse a obs jets hs hc hh sch (boxes.physical _) compactness

end Ricci5.PeriodMoments.AxialHolder
