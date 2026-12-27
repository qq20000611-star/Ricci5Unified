import Ricci5.CapMaterialInverse
import Ricci5.EguchiHansonFramedEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform inverse with moving test and insertion bases. The local
Schauder bound and model convergence are still geometric inputs. -/
noncomputable section
open Set Filter Topology
open Ricci5.EguchiHanson.Link.ShellTests
open Ricci5.EguchiHanson.Link Ricci5.PeriodMoments.Material
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Ricci5.Kummer.CapHeat.StripNorms
open Ricci5.CapMoments Ricci5.PeriodMoments
variable {D : ℕ → Type*} {P : ∀ n, D n → Type*} (a : StripNorms D P)

structure FramedBoxes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h1 : (0:ℝ)<1) (e : DyadicError) (α C H K G : ℝ) where
  index : ∀ n, D n → Type
  domain : ∀ n d, index n d → Set AxialPoint
  field : ∀ n d, index n d → AxialPoint → Ricci5.PeriodMoments.Coeff
  controls : ∀ n d B, 0≤B → (∀ i, BoxBound (domain n d i) α (field n d i) B) → a.Λ n d≤B
  data : ∀ n d i, Shells h1 (domain n d i) α C H (a.X n d) (a.Y n d) e n
  basis : ∀ n d i, InsertionBasis (domain n d i) α K G
  realize : ∀ n d i, ∀ x∈domain n d i,
    ∃ s : FramedSlice E (chartVol (e.positive n)) ((basis n d i).V x) (field n d i x),
      (data n d i).Models x s.converted

theorem framed_multiplier {h1 : (0:ℝ)<1} {e : DyadicError} {α C H K G : ℝ}
    (boxes : a.FramedBoxes E h1 e α C H K G)
    (hc : 0≤C) (hh : 0≤H) (hk : 0≤K) (hg : 0≤G) :
    a.MultiplierBound (frameConstant h1 e C H K G) e.error := by
  intro n d
  apply boxes.controls
  · exact mul_nonneg (frameConstant_nn h1 e C hh hk hg) (add_nonneg (a.data_nn n d)
      (mul_nonneg (e.error_nn n) (a.section_nn n d)))
  · intro i
    exact (boxes.data n d i).framed_estimate (boxes.basis n d i) (boxes.realize n d i)
      hc (a.section_nn n d) (a.data_nn n d) hh hk hg

end Ricci5.Kummer.CapHeat.StripNorms

namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.Kummer.CapHeat Ricci5.CapMoments

variable {X Y V : ℕ → Type*}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]
    {T L : ℕ → ℝ} {α : ℝ}

variable (a : Systems T L α X Y) (obs : Observations T L α X)

theorem framed_uniform_inverse {h1 : (0:ℝ)<1} {e : DyadicError} {S C H K G : ℝ}
    (jets : ∀ n, (a n).JetEstimates (V n))
    (hs : 0<S) (hc : 0≤C) (hh : 0≤H) (hk : 0≤K) (hg : 0≤G)
    (sch : (norms a obs).LocalSchauder S)
    (boxes : (norms a obs).FramedBoxes E h1 e α C H K G)
    (compactness : (norms a obs).Extraction) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N,
      ∃ (W : Y n →L[ℝ] X n) (R : Y n →L[ℝ] Space (T n) (L n) α),
        ∀ f, (a n).Solves f (W f) (R f) ∧
          (∀ w v, (a n).Solves f w v → w=W f ∧ v=R f) ∧
          ‖W f‖+obs.weight n (R f)≤B*‖f‖ ∧
          obs.weight n (R f)≤frameConstant h1 e C H K G*(‖f‖+e.error n*‖W f‖) := by
  have h := (norms a obs).framed_multiplier boxes hc hh hk hg
  obtain ⟨B,hB,N,hN⟩ := (norms a obs).uniform_projected_estimate hs
    (frameConstant_nn h1 e C hh hk hg) e.error_nn e.small sch h (compactness.compactness _)
  refine ⟨B,hB,N,fun n hn => ?_⟩
  obtain ⟨W,R,solve⟩ := (a n).full_inverse (jets n)
  refine ⟨W,R,fun f => ?_⟩
  let d : Solution a n := ⟨f,W f,R f,(solve f).1⟩
  exact ⟨(solve f).1,(solve f).2,hN n hn d,h n d⟩

end Ricci5.PeriodMoments.AxialHolder
