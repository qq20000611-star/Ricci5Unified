import Ricci5.KummerA7Cover

/-! # Spacetime envelopes for a moving family of measures -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

variable {X ι : Type*} [MeasurableSpace X] {T C t : ℝ} {μ : ℝ → Measure X}
    {f : ℝ → X → ℝ} {F : ι → ℝ → X → ℝ} {A B : ι → ℝ}

/-- Both bounds need only hold at almost every source time. The spatial
exceptional sets are measured using that source time's own volume. -/
structure Envelopes (T : ℝ) (μ : ℝ → Measure X) (f : ℝ → X → ℝ)
    (F : ι → ℝ → X → ℝ) (A B : ι → ℝ) : Prop where
  sup_nn : ∀ j, 0 ≤ A j
  mass_nn : ∀ j, 0 ≤ B j
  slice : ∀ j, ∀ᵐ s ∂volume.restrict (Ioo 0 T), Budget (μ s) (F j s) (A j) (B j)
  cover : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Covers (μ s) (f s) (fun j => F j s)

variable [Countable ι]

theorem Envelopes.integrated (e : Envelopes T μ f F A B)
    (sum : Summable (fun j => price (A j) (B j)))
    (p : ∀ s ∈ Ioo 0 t, ∀ y, 0 ≤ f s y) (c : 0 ≤ C) (a : 0 < t) (b : t ≤ T)
    (K : ℝ → X → ℝ) (g : ∀ s ∈ Ioo 0 t, Integrable (K s) (μ s))
    (m : ∀ s ∈ Ioo 0 t, (∫ y, K s y ∂μ s) = 1)
    (k : ∀ s ∈ Ioo 0 t, ∀ᵐ y ∂μ s, 0 ≤ K s y ∧ K s y ≤ C*(t-s)^(-(5/2):ℝ)) :
    (∫ s in (0:ℝ)..t, ∫ y, K s y*f s y ∂μ s) ≤
      (5/3*C^(2/5 : ℝ)) * ∑' j, price (A j) (B j) := by
  let L := fun j s => lag (A j) (C*B j) (t-s)
  let P := fun j => price (A j) (B j)
  let D := 5/3*C^(2/5 : ℝ)
  have q : 0 ≤ D := by unfold D; positivity
  have pn : ∀ j, 0 ≤ P j := fun j => price_nonneg (e.sup_nn j) (e.mass_nn j)
  have ls (j : ι) : IntegrableOn (L j) (Ioo 0 t) := by
    have i := (lag_int (e.sup_nn j) (mul_nonneg c (e.mass_nn j)) t 0).comp_sub_left t
    rw [sub_self,sub_zero] at i
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le a.le).mp i).mono_set Ioo_subset_Ioc_self
  let τ := volume.restrict (Ioo 0 t)
  have z : ae τ ≤ ae (volume.restrict (Ioo 0 T)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl b) le_rfl)
  let W (s : ℝ) := ∫ y, K s y*f s y ∂μ s
  have nn : ∀ᵐ s ∂τ, 0 ≤ W s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s d => integral_nonneg_of_ae
      ((k s d).mono fun y l => mul_nonneg l.1 (p s d y))
  have u : Covers τ W L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, z e.cover, z (ae_all_iff.mpr e.slice)]
      with s d h v
    have kn := (k s d).mono fun _ j => j.1
    have v' (j) := (v j).apply c (sub_pos.mpr d.2) (g s d) (m s d) (k s d)
    exact (h.multiply kn).integral (kn.mono fun y r => mul_nonneg r (p s d y))
      (fun j => (v' j).1) (fun j => (v' j).2.1) (L:=fun j => L j s) (fun j => (v' j).2.2)
  rw [intervalIntegral.integral_of_le a.le,integral_Ioc_eq_integral_Ioo]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg q (tsum_nonneg pn))).mp
  change ENNReal.ofReal (∫ s, W s ∂τ) ≤ ENNReal.ofReal (D * ∑' j, P j)
  rw [←tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg q (pn j))
    (sum.mul_left D)]
  exact u.integral nn ls (fun j => Eventually.of_forall fun _ =>
    lag_nonneg (e.sup_nn j) (mul_nonneg c (e.mass_nn j)) _)
    (fun j => charge_bound (e.sup_nn j) (e.mass_nn j) c a.le)

end Ricci5.A7
