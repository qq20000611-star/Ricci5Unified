import Ricci5.KummerOrbitExceptionalRowDerivative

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

variable {ι : Type} [Fintype ι] {n : ℕ} {i : Fin 4} {f g : ι → C2 → ℝ}
  {U : C2 → Two} {P : C2 → WedgeRows} {S T : Set C2}

theorem RowSource.step (b : ι → Two) (src : RowSource (n+1) T P U)
    (reg : ∀ x ∈ T, ContDiffAt ℝ (n+1 : ℕ) P x)
    (hf : ∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k))
    (dg : ∀ k, ChartWeakDerivative (f k) (tangentBasis i) (g k))
    (eq : EqOn (assembleTwo b f) U S) (st : S ⊆ T)
    {χ : C2 → ℝ} (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (sup : tsupport χ ⊆ S) {V : Set C2} (one : ∀ x ∈ V, χ x = 1) :
    RowSource n V P (assembleTwo b g) := by
  intro j
  obtain ⟨u,hu,_,eu⟩ := src j
  let a (k : ι) := χ * (fun x => P x (b k) j)
  have ha (k) : ContDiff ℝ (n+1 : ℕ) (a k) ∧ HasCompactSupport (a k) := by
    refine ⟨contDiff_iff_contDiffAt.mpr ?_,cp.mul_right⟩
    intro x
    by_cases hx : x ∈ S
    · exact (sm.contDiffAt.of_le (by simp)).mul
        ((ContinuousLinearMap.proj j : Period →L[ℝ] ℝ).contDiff.contDiffAt.comp x
          ((reg x (st hx)).clm_apply (contDiffAt_const (c:=b k))))
    · have inc : tsupport (a k) ⊆ S := tsupport_mul_subset_left.trans sup
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc x) hx))
  have expand (q : ι → C2 → ℝ) (x) :
      ∑ k, a k x * q k x = χ x * P x (assembleTwo b q x) j := by
    simp only [assembleTwo,a,Pi.mul_apply,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hf' : ChartOrder (n+1) (fun x => ∑ k, a k x * f k x) := by
    apply (hu.mul_smooth sm cp).congr_ae
    filter_upwards with x
    rw [expand,Pi.mul_apply]
    by_cases hx : x ∈ S
    · rw [eq hx,eu (st hx)]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@sup x) hx),zero_mul,zero_mul]
  refine ⟨_,differentiate_rows hf dg ha hf',?_,?_⟩
  · apply HasCompactSupport.intro cp.isCompact
    intro x hx
    rw [expand,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  · intro x hx
    dsimp only
    rw [expand,one x hx,one_mul]

end Ricci5.Kummer.Forms.IndependentMarking
