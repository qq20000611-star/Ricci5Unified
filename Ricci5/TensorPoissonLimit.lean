import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.SmoothTensorAllOrderCompleteness

/-! Arbitrary covariant rank. An L² limit is smooth if the iterated
connection Laplacians of the approximants are Cauchy in L². -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

namespace Ricci5.TensorPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) (s : ℕ)

local notation "A" => rawTensorConnLapIter (I:=I) g 0 s

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem iter_sub (j : ℕ) (u v : SmoothCcTensor g 0 s) :
    A j (u-v) = A j u - A j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rawTensorConnLapIter_succ,ih,rawTensorConnLapSmooth_sub]
    rfl

theorem cauchy_all_orders (F : ℕ → SmoothCcTensor g 0 s)
    (h : ∀ j : ℕ, CauchySeq (fun n => SmoothCcTensor.toL2 (A j (F n)))) (k : ℕ) :
    CauchySeq (fun n => SmoothCcTensor.toHs (g:=g) (r:=0) (s:=s) k (F n)) := by
  obtain ⟨C,hC,b⟩ := exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter g s k
  rw [Metric.cauchySeq_iff]
  intro ε he
  let δ := (ε / (C+1)) / ((k:ℝ)+1)
  have dpos : 0<δ := by unfold δ; positivity
  choose N HN using fun j => (Metric.cauchySeq_iff.mp (h j)) δ dpos
  refine ⟨(Finset.range (k+1)).sup N,?_⟩
  intro n hn m hm
  have step (j : ℕ) (hj : j∈Finset.range (k+1)) :
      ‖SmoothCcTensor.toL2 (A j (F n-F m))‖ ≤ δ := by
    rw [iter_sub,map_sub,← dist_eq_norm]
    have hi := Finset.le_sup (f:=N) hj
    exact (HN j n (hi.trans hn) m (hi.trans hm)).le
  rw [dist_eq_norm,← SmoothCcTensor.toHs_sub,tensorPouSobolevHilbert_norm_eq]
  refine (b _).trans_lt ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum step) hC).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hp : 0 < (k:ℝ)+1 := by positivity
  rw [show ((k:ℝ)+1)*δ=ε/(C+1) from mul_div_cancel₀ _ hp.ne', ← mul_div_assoc,
    div_lt_iff₀ (by positivity : 0<C+1)]
  nlinarith

theorem smooth_limit (F : ℕ → SmoothCcTensor g 0 s) (u : TensorL2 0 s g)
    (hu : Tendsto (fun n => SmoothCcTensor.toL2 (F n)) atTop (𝓝 u))
    (h : ∀ j : ℕ, CauchySeq (fun n => SmoothCcTensor.toL2 (A j (F n)))) :
    ∃ T : SmoothCcTensor g 0 s, SmoothCcTensor.toL2 T = u :=
  smoothCcTensor_limit_of_allOrders_toHs_cauchy g 0 s u F
    (fun k => cauchy_all_orders g s F h (2*k)) hu

end Ricci5.TensorPoisson
