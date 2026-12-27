import Ricci5.CapUniformInverse
import Ricci5.CapCoreExtraction
import Ricci5.EguchiHansonPhysicalBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A3 with shell integrals and model fields. The local Dirichlet and
Schauder inputs and the convergence of the scaled geometry are explicit. -/
noncomputable section
open Set Filter Topology
open Ricci5.EguchiHanson.Link.ShellTests
namespace Ricci5.Kummer.CapHeat.StripNorms
open Ricci5.CapMoments Ricci5.PeriodMoments
variable {D : ℕ → Type*} {P : ∀ n, D n → Type*} (a : StripNorms D P)

/-- Local descriptions of the multiplier after division by A/a². -/
structure PhysicalBoxes (h1 : (0:ℝ)<1) (e : DyadicError) (α C H : ℝ) where
  index : ∀ n, D n → Type
  domain : ∀ n d, index n d → Set AxialPoint
  field : ∀ n d, index n d → AxialPoint → Coeff
  controls : ∀ n d B, 0≤B → (∀ i, BoxBound (domain n d i) α (field n d i) B) → a.Λ n d≤B
  moment : ∀ n d i, PhysicalBox h1 (domain n d i) α C H (a.X n d) (a.Y n d) e n (field n d i)


def PhysicalBoxes.projected {h1 : (0:ℝ)<1} {e : DyadicError} {α C H : ℝ}
    (p : a.PhysicalBoxes h1 e α C H) (hc : 0≤C) :
    a.ProjectedBoxes e α (3*cost C) (2/mass h1) (36*mass h1*H) where
  index := p.index
  domain := p.domain
  field := p.field
  controls := p.controls
  moment n d i := (p.moment n d i).moments hc (a.section_nn n d) (a.data_nn n d)

def Extraction : Prop :=
  ∀ (n : ℕ → ℕ) (d : ∀ k, D (n k)) (p : ∀ k, P (n k) (d k)),
    Tendsto n atTop atTop →
    (∀ k, 0<a.total (n k) (d k)) →
    Tendsto (fun k => a.Y (n k) (d k)/a.total (n k) (d k)) atTop (𝓝 0) →
    Tendsto (fun k => a.Λ (n k) (d k)/a.total (n k) (d k)) atTop (𝓝 0) →
    Nonempty (ExtractedCharts (fun k => a.value (n k) (d k) (p k)/a.total (n k) (d k)))


theorem Extraction.compactness (h : a.Extraction) : a.ModelCompactness :=
  fun n d p hn pos y l => (h n d p hn pos y l).map ExtractedCharts.charts

end Ricci5.Kummer.CapHeat.StripNorms

namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.Kummer.CapHeat Ricci5.CapMoments

variable {X Y V : ℕ → Type*}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]
    {T L : ℕ → ℝ} {α : ℝ}

variable (a : Systems T L α X Y) (obs : Observations T L α X)

theorem physical_uniform_inverse {h1 : (0:ℝ)<1} {e : DyadicError} {S C H : ℝ}
    (jets : ∀ n, (a n).JetEstimates (V n))
    (hs : 0<S) (hc : 0≤C) (hh : 0≤H)
    (sch : (norms a obs).LocalSchauder S)
    (boxes : (norms a obs).PhysicalBoxes h1 e α C H)
    (compactness : (norms a obs).Extraction) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N,
      ∃ (W : Y n →L[ℝ] X n) (R : Y n →L[ℝ] Space (T n) (L n) α),
        ∀ f, (a n).Solves f (W f) (R f) ∧
          (∀ w v, (a n).Solves f w v → w=W f ∧ v=R f) ∧
          ‖W f‖+obs.weight n (R f)≤B*‖f‖ ∧
          obs.weight n (R f)≤projectionConstant e (3*cost C) (2/mass h1) (36*mass h1*H)*(‖f‖+e.error n*‖W f‖) := by
  have m := mass_pos h1
  have k := cost_nn C
  exact uniform_inverse a obs jets hs (by positivity) (by positivity) (by positivity)
    sch (boxes.projected _ hc) (compactness.compactness _)

end Ricci5.PeriodMoments.AxialHolder
