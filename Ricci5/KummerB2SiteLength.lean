import Ricci5.KummerB2Regions
import Ricci5.KummerB2MetricAtlas
import Ricci5.KummerB2DualBound

/-! # Dual lengths in a moving physical chart, for arbitrary K3 metrics -/
open Bundle Manifold
noncomputable section
open Filter Topology Set Matrix
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open RealGeometry
open Schauder.SecondOrder.Change
open Concentration.Physical (rough_smul)
open Metric (ball)
local notation "∞" => (⊤ : ℕ∞)
variable [FlatShape] {Ω ι : Type*}
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical
variable {ref : Metric}


theorem from_frame (P : Metric) (y : Resolved) (b : Fin 4 → TangentSpace realModel y)
    (A : Mx) (hA : A.PosDef) (hb : ∀ i j, P.inner y (b i) (b j) = A i j)
    (T : Section P) (v : X) (e : ∀ i, v i = readReal T y (b i)) :
    Physical.length (energy P) (readForm T) y = Dilation.dualLength A v := by
  obtain ⟨B,hB,_⟩ := basis_of_metric_entries P y b A hA hb
  let U := fun w : C2 => complexTangent y (∑ i, coord w i • b i)
  have r : Represents (energy P) U A := by
    refine ⟨hA,fun w => ?_⟩
    simp only [U,energy,ContinuousLinearEquiv.symm_apply_apply,map_sum,map_smul,
      _root_.sum_apply,_root_.smul_apply,smul_eq_mul,hb,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_metric_symm hA j i]; ring
  have surj : Function.Surjective U := by
    intro z
    refine ⟨coord.symm (fun i => B.repr ((complexTangent y).symm z) i),?_⟩
    simp only [U,ContinuousLinearEquiv.apply_symm_apply,← hB,B.sum_repr]
  apply r.length_eq surj
  intro w
  unfold U
  rw [read_eval]
  simp only [dotProduct,e,map_sum,map_smul,smul_eq_mul,mul_comm]

namespace MetricAtlas
variable (a : MetricAtlas Ω ι ref)

theorem length (w i v x) (hx : x ∈ ball (0:X) a.R) :
    Physical.length (energy (a.P w)) (form ref v) (a.chart w i x) =
      Dilation.dualLength (a.G w i x) (a.read w i v x) := by
  obtain ⟨Y,t⟩ := a.site w i x hx
  let T := reindex ref (a.P w) v
  let b := fun j : IX => (a.s w i)⁻¹ • Y j (a.chart w i x)
  have r := t.self_of_nhds
  have s := a.radius w i
  refine from_frame (a.P w) _ b _ (a.metric.positive (w,i) _ hx) ?_ T _ ?_
  · intro j k
    have h : (a.s w i)^2 * a.G w i x j k = _ := r.metric j k
    simp only [b,map_smul,_root_.smul_apply,smul_eq_mul,← h]
    field_simp
  intro j
  have h : a.s w i * a.read w i v x j = _ := r.form T j
  simp only [b,map_smul,smul_eq_mul,← h]
  field_simp

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

