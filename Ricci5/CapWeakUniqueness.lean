import Ricci5.CapDifferenceEnergy
import Ricci5.ParabolicEnergySummation

/-! Uniqueness for a non-autonomous finite coupled system, with no
smallness on the lower-order terms on the reference time slab. -/
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (𝓡∂ n) M) {T : ℝ}
private abbrev Mass := Lp ℝ 2 (riemannianVolumeMeasure (I:=𝓡∂ n) (M:=M) g)

variable {ι : Type*} [Fintype ι]

theorem block_weak_unique (ht : 0<T)
    (A : ℝ → EnergyProduct ι (H1ComplDirichlet g) →L[ℝ] EnergyProduct ι (H1ComplDirichlet g))
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C)
    {u v f : timeL2 (EnergyProduct ι (H1ComplDirichlet g)) T} {u₀ : EnergyProduct ι (Mass g)}
    {D : ℝ} (hD : 0≤D)
    (lower : ∀ᵐ t ∂timeMeasure T, ∀ x : EnergyProduct ι (H1ComplDirichlet g),
      0≤⟪A t x,x⟫_ℝ+D*‖blockDiag ι (H1ComplDirichletToLp g) x‖^2)
    (hu : BlockWeak (H1ComplDirichletToLp g) A f u₀ u)
    (hv : BlockWeak (H1ComplDirichletToLp g) A f u₀ v) : u=v := by
  let J := H1ComplDirichletToLp g
  let d := fun t => u t-v t
  let F := fun (i : ι) t => 2*⟪d t i,-((A t).adjoint (d t)) i⟫_ℝ
  have energies := component_difference_balance g ht A am ab hu hv
  choose E con nn init eq ints balances using energies
  have allEq : ∀ᵐ t ∂timeMeasure T, ∀ i, E i t=‖J (d t i)‖^2 := ae_all_iff.mpr eq
  have bd : ∀ᵐ t ∂timeMeasure T, (∑ i, F i t)≤2*D*∑ i, E i t := by
    filter_upwards [allEq,lower] with t ee lo
    have val : (∑ i, E i t)=‖blockDiag ι J (d t)‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ => ee i
    have grad : (∑ i, F i t)= -(2*⟪A t (d t),d t⟫_ℝ) := by
      rw [←ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply]
      simp only [F,inner_neg_right,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum]
    rw [val,grad]
    have q : 0≤⟪A t (d t),d t⟫_ℝ+D*‖blockDiag ι J (d t)‖^2 := lo (d t)
    linarith
  have vanish := finite_energy_zero (show 0≤2*D by positivity) E F con nn init ints balances bd
  apply Lp.ext
  have atT : ∀ᵐ t ∂timeMeasure T, t∈Icc (0:ℝ) T := ae_restrict_mem measurableSet_Icc
  filter_upwards [allEq,atT] with t ee tm
  apply sub_eq_zero.mp
  change d t=0
  ext i
  have zero : ‖J (d t i)‖^2=0 := (ee i).symm.trans (vanish i t tm)
  have eqz : J (d t i)=0 := by simpa using zero
  exact H1ComplDirichletToLp_injective g (eqz.trans (map_zero J).symm)
end Ricci5.Parabolic
