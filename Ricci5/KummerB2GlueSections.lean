import Ricci5.KummerB2LocalExpansion
import Ricci5.KummerB2Sheaf

/-! # Gluing at a fixed parameter in the given Kummer smooth structure -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Metric (ball)
variable [FlatShape] {Ω ι : Type*} {ref : Metric}
open Matrix
namespace MetricAtlas
variable (a : MetricAtlas Ω ι ref)


theorem smooth_section (sm : a.SmoothInverse) (w) (b : ι → X → X)
    (hb : ∀ i j, ContDiffAt ℝ ∞ (fun y => b i y j) 0)
    (u : ∀ y : Resolved, TensorRSSpace 0 1 realModel y)
    (hu : ∀ i x, x ∈ ball 0 a.R → ∃ v, a.read w i v x = b i x ∧
      u (a.chart w i x) = atPoint ref (a.chart w i x) v) :
    ∃ v : Section ref, ∀ i x, x ∈ ball 0 a.R → a.read w i v x = b i x := by
  have smooth : ContMDiff realModel (realModel.prod 𝓘(ℝ,TensorRSModel 0 1 ℝ R4)) ∞
      (fun y => (⟨y,u y⟩ : TotalSpace (TensorRSModel 0 1 ℝ R4)
        (fun x : Resolved => TensorRSSpace 0 1 realModel x))) := by
    intro y
    obtain ⟨i,rfl⟩ := a.center w y
    obtain ⟨e,f,hf,eq⟩ := a.expansion_at sm w i (b i) (hb i) u (hu i)
    have h := ContMDiffAt.sum_section (s:=Finset.univ)
      (t:=fun j : IX => fun z : Resolved => f j z • atPoint ref z (e j))
      (fun j _ => (hf j).smul_section ((e j).toSection.contMDiff _))
    apply h.congr_of_eventuallyEq
    filter_upwards [eq] with x hx
    simp only [hx]
  let v : Section ref := ⟨⟨u,smooth⟩, HasCompactSupport.of_compactSpace _⟩
  refine ⟨v,fun i x hx => ?_⟩
  obtain ⟨z,hz,h⟩ := hu i x hx
  exact ((a.eq_iff w i x hx v z).mpr h).trans hz

theorem glue_at (sm : a.SmoothInverse) (w) (b : ι → X → X)
    (hb : ∀ i j, ContDiffAt ℝ ∞ (fun y => b i y j) 0)
    (pair : ∀ i x, x ∈ ball (0:X) a.R → ∀ k y, y ∈ ball (0:X) a.R →
      ∃ v, a.read w i v x = b i x ∧ a.read w k v y = b k y) :
    ∃ v, ∀ i x, x ∈ ball (0:X) a.R → a.read w i v x = b i x := by
  have h0 := Metric.mem_ball_self (x:=(0:X)) a.pos
  choose site hs using a.center w
  choose z hz using fun y => a.onto w (site y) 0 h0 (b (site y) 0)
  refine a.smooth_section sm w b hb (fun y => atPoint ref y (z y)) ?_
  intro i x hx
  let y := a.chart w i x
  obtain ⟨v,hv,h⟩ := pair i x hx (site y) 0 h0
  refine ⟨v,hv,?_⟩
  have k := (a.eq_iff w (site y) 0 h0 (z y) v).mp ((hz y).trans h.symm)
  rw [show a.chart w (site y) 0 = y from hs y] at k
  exact k

theorem glue {W : Type*} {m : ℕ} (sm : a.SmoothInverse) (M : Marking a.atlas W m) :
    M.Glue := by
  intro w b hb pair
  have e (i) : a.read (M.idx w 0) i = M.read w i := M.fixed w 0 i
  simp_rw [← e] at pair ⊢
  exact a.glue_at sm _ b (fun i j => hb i j 0 (Metric.mem_ball_self a.pos)) pair

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

