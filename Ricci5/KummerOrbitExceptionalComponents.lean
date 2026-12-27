import Ricci5.KummerOrbitExceptionalDifferentiate

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

variable {n : ℕ} {v : C2}

theorem ChartWeakDerivative.scale {f g : C2 → ℝ}
    (d : ChartWeakDerivative f v g) (c : ℝ) :
    ChartWeakDerivative (fun x => c*f x) v (fun x => c*g x) := by
  refine ⟨d.1.const_mul c,?_⟩
  intro φ hs hc
  simp only [mul_assoc,integral_const_mul,d.2 φ hs hc,mul_neg]

theorem ChartOrder.scale {f : C2 → ℝ} (h : ChartOrder n f) (c : ℝ) :
    ChartOrder n (fun x => c*f x) := by
  induction n generalizing f with
  | zero => exact h.mem.const_mul c
  | succ n ih =>
    rw [ChartOrder] at h ⊢
    refine ⟨ih h.1,fun i => ?_⟩
    obtain ⟨g,dg,hg⟩ := h.2 i
    exact ⟨_,dg.scale c,ih hg⟩

variable {ι : Type} [Fintype ι] {f g : ι → C2 → ℝ}

def assembleTwo (b : ι → Two) (f : ι → C2 → ℝ) (x : C2) : Two :=
  ∑ k, f k x • b k

theorem assembleTwo_derivative (b : ι → Two) (hf : ∀ k, MemLp (f k) 2 windowHaar)
    (dg : ∀ k, ChartWeakDerivative (f k) v (g k)) :
    FieldDerivative (assembleTwo b f) v (assembleTwo b g) ∧
    MemLp (assembleTwo b g) 2 windowHaar := by
  constructor
  · intro L
    simp only [assembleTwo,map_sum,map_smul,smul_eq_mul,mul_comm _ (L _)]
    exact ChartWeakDerivative.sum (fun k => (hf k).const_mul (L (b k)))
      (fun k => (dg k).scale (L (b k)))
  · refine memLp_finsetSum Finset.univ (f:=fun k x => g k x • b k) ?_
    intro k _
    let A := ContinuousLinearMap.toSpanSingleton ℝ (b k)
    exact A.lipschitzWith.comp_memLp (map_zero A) (dg k).1

theorem assembleTwo_order (b : ι → Two) (hf : ∀ k, ChartOrder n (f k))
    (L : Two →L[ℝ] ℝ) : ChartOrder n (fun x => L (assembleTwo b f x)) := by
  simp only [assembleTwo,map_sum,map_smul,smul_eq_mul,mul_comm _ (L _)]
  exact chartOrder_sum fun k => (hf k).scale (L (b k))

theorem InteriorOrder.components {o : C2} {r ρ : ℝ} {U : C2 → Two}
    (h : InteriorOrder n o ρ U) (hr : r ∈ Ioo (0:ℝ) ρ) (b : Module.Basis ι ℝ Two) :
    ∃ f : ι → C2 → ℝ, (∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k)) ∧
      EqOn (assembleTwo b f) U (closedBall o r) := by
  let _ := two_finite
  choose f e using fun k => h r hr (b.coord k).toContinuousLinearMap
  refine ⟨f,fun k => ⟨(e k).1,(e k).2.1⟩,fun x hx => ?_⟩
  exact (Finset.sum_congr rfl (fun k _ => congrArg (fun t : ℝ => t • b k)
    ((e k).2.2 hx))).trans (b.sum_repr (U x))

end Ricci5.Kummer.Forms.IndependentMarking
