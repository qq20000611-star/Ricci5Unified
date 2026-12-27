import Ricci5.KummerFlatControl
import Ricci5.KummerFlatRoughLength

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transfer to a flat limit domain. The equation passes at each fixed
interior point and the physical norm passes at moving points. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatCone
open Hopf LocalMetric LocalMetric.ShiftedSlice
open ChartCompactness
variable {Ω : Set Source} {c : ℝ} {g : ℕ → Source → Mat} {u : ℕ → Source → Source}
  {v : Source → Source} {φ : ℕ → ℕ}

structure FlatRoughData (Ω : Set Source) (c : ℝ) (g : ℕ → Source → Mat)
    (u : ℕ → Source → Source) : Prop where
  bounds : OpenC2Bounds Ω u
  metric : FlatControl Ω c g
  residual : ∀ x ∈ Ω, Tendsto (fun n =>
    Dilation.dualLength (g n x) (roughOne (g n) (u n) x)) atTop (𝓝 0)

structure FlatRoughLimit (Ω : Set Source) (c : ℝ) (g : ℕ → Source → Mat)
    (u : ℕ → Source → Source) (v : Source → Source) : Prop where
  reg : ∀ x ∈ Ω, ∀ j, ContDiffAt ℝ 2 (fun y => v y j) x
  eqn : ∀ x ∈ Ω, ∀ j, roughOne (flatMetric c) v x j = 0
  value : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))
  length : ∀ {x : ℕ → Source} {p : Source}, p ∈ Ω → Tendsto x atTop (𝓝 p) →
    Tendsto (fun n => Dilation.dualLength (g n (x n)) (u n (x n))) atTop
      (𝓝 (Dilation.dualLength (flatMetric c p) (v p)))

theorem FlatRoughData.subseq (h : FlatRoughData Ω c g u) (hm : StrictMono φ) :
    FlatRoughData Ω c (g ∘ φ) (u ∘ φ) :=
  ⟨h.bounds.subseq hm,h.metric.subseq hm,fun x hx => (h.residual x hx).comp hm.tendsto_atTop⟩

theorem FlatRoughData.extract (h : FlatRoughData Ω c g u) (hc : 0<c)
    (ho : IsOpen Ω) (ne : Ω.Nonempty) :
    ∃ (φ : ℕ → ℕ) (v : Source → Source), StrictMono φ ∧
      FlatRoughLimit Ω c (g ∘ φ) (u ∘ φ) v := by
  obtain ⟨φ,v,hm,H⟩ := h.bounds.extract ho ne
  have h' := h.subseq hm
  refine ⟨φ,v,hm,?_,?_,fun x hx => H.value.pointwise ⟨x,hx⟩,?_⟩
  · intro x hx j
    let L : Source →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact L.contDiff.contDiffAt.comp _ (H.reg _ hx)
  · intro x hx
    have tx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    exact (H.covector ho hx h'.bounds tx).harmonic (h'.metric.jets ho hx tx)
      (flat_pos hc x) (h'.residual _ hx)
  · intro x p hp hx
    exact (H.covector ho hp h'.bounds hx).length (h'.metric.jets ho hp hx) (flat_pos hc p).det_pos.ne'

theorem FlatRoughLimit.marked_zero (h : FlatRoughLimit Ω c g u v)
    {x : ℕ → Source} {p : Source} (hp : p∈Ω) (hx : Tendsto x atTop (𝓝 p)) (hz : v p = 0) :
    Tendsto (fun n => Dilation.dualLength (g n (x n)) (u n (x n))) atTop (𝓝 0) := by
  simpa [hz,Dilation.dualLength] using! h.length hp hx

end Ricci5.Kummer.FlatCone
