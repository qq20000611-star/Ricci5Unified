import Ricci5.KummerB3Projection
import Ricci5.KummerB3Central

/-! # Energy of the period velocity without negative-form pointwise estimates -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

open Entries

theorem frame_size {b E : Mat} {K : ℝ} (e : E*Eᵀ=b) (h : Size b K) :
    Size E (Real.sqrt K) := by
  intro i j
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,sq]
  apply le_trans _ ((le_abs_self _).trans (h i i))
  rw [← e,Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun l => E i l*E i l)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

theorem pull_size {b E S : Mat} {K r : ℝ} (e : E*Eᵀ=b) (h : Size b K)
    (a : 0 ≤ K) (t : 0 ≤ r) (u : Size S r) : Size (pull E S) (16*K*r) := by
  have k := frame_size e h
  have kt : Size Eᵀ (Real.sqrt K) := fun _ _ => k _ _
  apply Eq.mp (congrArg (Size (pull E S)) ?_) ((kt.mul u (Real.sqrt_nonneg _)).mul k (by positivity))
  norm_num [I]
  nlinarith [congrArg (fun s => s*r) (Real.sq_sqrt a)]

theorem density_size {A : Mat} {r : ℝ} (e : Size A r) : |pair A A| ≤ 8*r^2 := by
  rw [abs_of_nonneg (show 0 ≤ pair A A from div_nonneg (pair_self_nonneg _) (by norm_num))]
  have h : tensorPair A A ≤ ∑ _i : I, ∑ _j : I, r^2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [← sq]
    exact sq_le_sq.mpr ((e i j).trans (le_abs_self _))
  norm_num [I] at h
  unfold pair; linarith

theorem action_energy {A S : Mat} {K r : ℝ} (a : Size A K) (s : Size S r)
    (ka : 0 ≤ K) (sr : 0 ≤ r) :
    |pair (action S A) (action S A)| ≤ (512*K^2)*r^2 := by
  have st : Size Sᵀ r := fun _ _ => s _ _
  have h : Size (action S A) (8*K*r) := by
    intro i j
    apply (abs_add_le _ _).trans
    apply (add_le_add (s.mul a sr i j) (a.mul st ka i j)).trans_eq
    norm_num [I]; ring
  exact (density_size h).trans_eq (by ring)

variable {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ} {z : Axial} {c d : ℝ}
  {u : X → Point} {Z : X → Test} (h : Fibre μ H p z i β c d u Z)
namespace Fibre
variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] [PreconnectedSpace X]

include h in
theorem positive_size {V : ℝ} (v : 0 < V) (vol : V ≤ μ.real univ) (l : ι) (x : X) :
    Size (rightQuaternion ((h.m.plus l).a x)) (Real.sqrt (2/V)) := by
  let A := fun x => rightQuaternion ((h.m.plus l).a x)
  have r : ‖h.m.A l‖^2 = μ.real univ * pair (A x) (A x) := by
    rw [← real_inner_self_eq_norm_sq,h.m.F.eval,← smul_eq_mul,← integral_const]
    apply integral_congr_ae
    filter_upwards [h.m.positive l] with y e
    rw [e]
    exact (h.m.plus l).constant_length y x
  have b := h.dz.frame.plus.bound l
  have o := mul_le_mul_of_nonneg_right vol (pair_self_nonneg (A x))
  intro j k
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply (entry_le (A x) j k).trans
  apply (le_div_iff₀ v).mpr
  rw [r,pair] at b
  linarith only [o,b]

omit [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]
  [PreconnectedSpace X] in
theorem energy (l : ι) :
    ‖h.dz.C 0 (h.m.A l)‖^2 =
      ∫ x, let f := action (h.dz.U 0 x) (rightQuaternion ((h.m.plus l).a x))
           pair f f ∂μ := by
  rw [← real_inner_self_eq_norm_sq,h.m.F.eval]
  apply integral_congr_ae
  filter_upwards [h.dz.acts (h.m.A l),h.m.positive l] with x e g
  simp only [e,g]

end Fibre
end Ricci5.Kummer.Projection.Tensor
