import Ricci5.ParabolicEnergyGrowth

/-! Energy growth after summation. The individual components need not
be dissipative. Only the total right-hand side has an upper bound. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem finite_energy_zero {ι : Type*} [Fintype ι] {T D : ℝ} (hD : 0≤D)
    (E F : ι → ℝ → ℝ) (con : ∀ i, ContinuousOn (E i) (Icc 0 T))
    (nn : ∀ i t, 0≤E i t) (init : ∀ i, E i 0=0)
    (ints : ∀ i, Integrable (F i) (timeMeasure T))
    (eqn : ∀ i, ∀ a b, a∈Icc (0:ℝ) T → b∈Icc (0:ℝ) T →
      E i b-E i a=∫ t in a..b, F i t)
    (growth : ∀ᵐ t ∂timeMeasure T, (∑ i, F i t)≤D*∑ i, E i t) :
    ∀ i, ∀ t∈Icc (0:ℝ) T, E i t=0 := by
  let G := fun t => ∑ i, E i t
  have bound (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤T)
      (M : ℝ) (up : ∀ t∈Icc a b, G t≤M) : G b-G a≤(b-a)*D*M := by
    have ha' : a∈Icc (0:ℝ) T := ⟨ha,hab.trans hb⟩
    have hb' : b∈Icc (0:ℝ) T := ⟨ha.trans hab,hb⟩
    have sub : Icc a b⊆Icc (0:ℝ) T := Icc_subset_Icc ha hb
    have int (i : ι) (_ : i∈Finset.univ) : IntervalIntegrable (F i) volume a b := by
      rw [intervalIntegrable_iff]
      exact (ints i).mono_measure (Measure.restrict_mono
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha' hb')) le_rfl)
    have tot : IntervalIntegrable (fun t => ∑ i, F i t) volume a b := by
      rw [intervalIntegrable_iff]
      exact integrable_finsetSum _ fun i hi => (intervalIntegrable_iff.mp (int i hi))
    have lim : (fun t => ∑ i, F i t) ≤ᵐ[volume.restrict (Icc a b)] (fun _ => D*M) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono (Measure.restrict_mono sub le_rfl) growth] with t ht hg
      exact hg.trans (mul_le_mul_of_nonneg_left (up t ht) hD)
    calc
      _ = ∑ i, (E i b-E i a) := by unfold G; rw [Finset.sum_sub_distrib]
      _ = ∑ i, ∫ t in a..b, F i t := Finset.sum_congr rfl fun i _ => eqn i a b ha' hb'
      _ = ∫ t in a..b, ∑ i, F i t := (intervalIntegral.integral_finsetSum int).symm
      _ ≤ ∫ _ in a..b, D*M := intervalIntegral.integral_mono_ae_restrict hab tot intervalIntegrable_const lim
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_assoc]
  have gg : ∀ t∈Icc (0:ℝ) T, G t=0 := zero_of_local_energy_growth hD
    (continuousOn_finsetSum _ (fun i _ => con i))
    (fun t => Finset.sum_nonneg fun i _ => nn i t) (by simp [G,init]) bound
  intro i t ht
  exact le_antisymm ((Finset.single_le_sum (f:=fun i => E i t)
    (fun j _ => nn j t) (Finset.mem_univ i)).trans_eq (gg t ht)) (nn i t)

end Ricci5.Parabolic
