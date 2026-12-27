import Ricci5.KummerB3Pure

/-! # Pointwise energy identity for harmonic two-forms -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm


namespace Forms
def exterior (D : First I) (i j k : I) := D i j k + D j k i + D k i j
def div (D : First I) (j : I) := ∑ k, D k k j

def normD (D : First I) := ∑ i, ∑ j, ∑ k, (exterior D i j k)^2
def normδ (D : First I) := ∑ j, (div D j)^2

theorem cyclic_exterior (D : First I) (i j k) : exterior D j k i = exterior D i j k := by
  unfold exterior; ring

theorem first_energy (D : First I) :
    ∑ i, ∑ j, ∑ k, D i j k * exterior D i j k = normD D/3 := by
  let f (i j k) := D i j k * exterior D i j k
  have cycle (g : I → I → I → ℝ) :
      ∑ i, ∑ j, ∑ k, g j k i = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have e (i j k) : (exterior D i j k)^2 = f i j k + f j k i + f k i j := by
    unfold f
    rw [cyclic_exterior D i j k,cyclic_exterior D j k i,cyclic_exterior D i j k]
    unfold exterior
    ring
  have a := cycle (fun i j k => f j k i)
  change ∑ i, ∑ j, ∑ k, f k i j = ∑ i, ∑ j, ∑ k, f j k i at a
  unfold normD
  change ∑ i, ∑ j, ∑ k, f i j k = _
  simp only [e,Finset.sum_add_distrib]
  linarith [cycle f]

def energy (q : NormalData) : VectorJet where
  val i := 2*(∑ j, q.val i j*div q.d j) + ∑ j, ∑ k, q.val j k*exterior q.d i j k
  d a i := 2*(∑ j, (q.d a i j*div q.d j + q.val i j*div (q.dd a) j)) +
    ∑ j, ∑ k, (q.d a j k*exterior q.d i j k + q.val j k*exterior (q.dd a) i j k)

theorem lap_eq (F : Curv) (i j : I) : exteriorLap F i j =
    -div (F i) j + div (F j) i - ∑ k, exterior (F k) k i j := by
  simp only [exteriorLap,exterior,div,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem lap_pair {q : NormalData} (h : q.valᵀ = -q.val) :
    tensorPair q.val (exteriorLap q.dd) =
    -(2*(∑ i, ∑ j, q.val i j*div (q.dd i) j) +
      ∑ i, ∑ j, ∑ k, q.val j k*exterior (q.dd i) i j k) := by
  have e : (∑ i, ∑ j, q.val i j*div (q.dd j) i) =
      -(∑ i, ∑ j, q.val i j*div (q.dd i) j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [skew_entry h i j,neg_mul]
  have k : (∑ i, ∑ j, ∑ k, q.val i j*exterior (q.dd k) k i j) =
      ∑ k, ∑ i, ∑ j, q.val i j*exterior (q.dd k) k i j := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  conv_lhs => simp only [tensorPair,lap_eq,mul_sub,mul_add,mul_neg,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [e,k]
  ring

theorem energy_trace (q : NormalData) (h : q.valᵀ = -q.val) :
    (energy q).d.trace =
    2*normδ q.d + normD q.d/3 - tensorPair q.val (exteriorLap q.dd) := by
  have e : (∑ i, ∑ j, q.d i i j*div q.d j) = normδ q.d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul,sq]
    rfl
  change (∑ i, (energy q).d i i) = _
  simp only [energy,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [e,first_energy,lap_pair h]
  ring

theorem harmonic_nonneg (q : NormalData) (h : q.valᵀ = -q.val)
    (w : exteriorLap q.dd = 0) (j) :
    (div q.d j)^2 ≤ (energy q).d.trace := by
  rw [energy_trace q h,w,show tensorPair q.val 0 = 0 by simp [tensorPair],sub_zero]
  have k : (div q.d j)^2 ≤ normδ q.d :=
    Finset.single_le_sum (f := fun i => (div q.d i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have f : 0 ≤ normD q.d := by unfold normD; positivity
  linarith [sq_nonneg (div q.d j)]

end Forms
end Ricci5.Kummer.Projection.Tensor
