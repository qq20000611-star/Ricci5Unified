import Ricci5.KummerPeriodLinearization

/-! Scalar variation in the normal-frame conventions of B2. No
commutation of the two derivative indices is needed for the trace. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric

theorem trace_twiceRicci (F : Curv) (s : ∀ i j, (F i j)ᵀ=F i j) :
    trace (twiceRicci F)=2*trace (dBianchi F) - ∑ i, trace (F i i) := by
  have a (i j k l) : F i j l k=F i j k l :=
    congrFun (congrFun (s i j) k) l
  have b (i k) :
      dGamma F k i i k - dGamma F i i k k =
       2 * F k i k i - F k k i i - F i i k k := by
    rw [dGamma,dGamma,a k i k i]
    ring
  have c : (∑ i, ∑ k, F k i k i)=∑ i, ∑ k, F i k k i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => a i k k i
  have d : (∑ i, ∑ k, F k k i i)=∑ i, ∑ k, F i i k k := Finset.sum_comm
  simp only [trace,diag_apply,twiceRicci,b,dBianchi,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_div,c,d]
  ring

theorem harmonic_trace_of_linearized {F : Curv} (s : ∀ i j, (F i j)ᵀ=F i j)
    (r : twiceRicci F=0) (b : dBianchi F=0) :
    (∑ i, trace (F i i))=0 := by
  have q := trace_twiceRicci F s
  rw [r,b,trace_zero] at q
  linarith

end Ricci5.PeriodMoments.PeriodForm
