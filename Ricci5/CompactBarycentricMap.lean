import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-! A finite averaging operator on a convex set has a fixed point whenever
Brouwer holds on its coefficient ball. Square roots of the weights encode the
simplex on the sphere; the unused mass inside the ball goes to one fixed point. -/
noncomputable section
open Set Function Metric
namespace Ricci5.Coupling
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
variable {ι : Type*} [Fintype ι]
private abbrev Coeff (ι : Type*) := EuclideanSpace ℝ ι
private abbrev Ball (ι : Type*) [Fintype ι] := closedBall (0:Coeff ι) 1

theorem finite_barycentric_fixed {K : Set E} (cv : Convex ℝ K) (p₀ : K) (p : ι → K)
    (w : ι → K → ℝ) (cw : ∀ i, Continuous (w i)) (nw : ∀ i x, 0≤w i x)
    (sw : ∀ x, ∑ i, w i x=1)
    (brouwer : ∀ f : Ball ι → Ball ι, Continuous f → ∃ y, f y=y) :
    ∃ x : K, (x:E)=∑ i, w i x • (p i:E) := by
  classical
  let pts (i : Option ι) : E := i.elim (p₀:E) (fun j => (p j:E))
  let weights (i : Option ι) (y : Ball ι) : ℝ :=
    i.elim (1-‖y.val‖^2) (fun j => (y.val j)^2)
  have pos (i : Option ι) (y : Ball ι) : 0≤weights i y := by
    cases i with
    | none =>
      change 0≤1-‖y.val‖^2
      have inside := mem_closedBall_zero_iff.mp y.property
      nlinarith [sq_nonneg (1-‖y.val‖),mul_nonneg (sub_nonneg.mpr inside) (add_nonneg (show (0:ℝ)≤1 by norm_num) (norm_nonneg y.val))]
    | some j => exact sq_nonneg _
  have sum (y : Ball ι) : ∑ i, weights i y=1 := by
    rw [Fintype.sum_option]
    simp [weights,EuclideanSpace.real_norm_sq_eq]
  have ptsK (i : Option ι) : pts i∈K := by cases i with | none => exact p₀.property | some j => exact (p j).property
  let decode (y : Ball ι) : K := ⟨∑ i, weights i y • pts i,
    cv.sum_mem (fun i _ => pos i y) (sum y) (fun i _ => ptsK i)⟩
  have cwgt (i : Option ι) : Continuous (weights i) := by
    cases i with
    | none => exact continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)
    | some j => exact (((EuclideanSpace.proj j : Coeff ι →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2)
  have cd : Continuous decode := (continuous_finsetSum Finset.univ
    (fun i _ => (cwgt i).smul continuous_const)).subtype_mk _
  let vec (x : K) : Coeff ι := WithLp.toLp 2 (fun i => Real.sqrt (w i x))
  have length (x : K) : ‖vec x‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (Real.sqrt (w i x))^2)=1
    simpa only [Real.sq_sqrt (nw _ _)] using (sw x)
  let encode (x : K) : Ball ι := ⟨vec x,mem_closedBall_zero_iff.mpr (by nlinarith [length x,norm_nonneg (vec x)])⟩
  have ce : Continuous encode :=
    ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi fun i => Real.continuous_sqrt.comp (cw i))).subtype_mk _
  obtain ⟨y,fixed⟩ := brouwer (encode ∘ decode) (ce.comp cd)
  let x := decode y
  have id : (decode (encode x):E)=(x:E) := congrArg (fun v : Ball ι => (decode v:E)) fixed
  refine ⟨x,id.symm.trans ?_⟩
  change (∑ i, weights i (encode x) • pts i)=_
  rw [Fintype.sum_option]
  simp [weights,pts,encode,length,vec,Real.sq_sqrt (nw _ _)]

end Ricci5.Coupling
