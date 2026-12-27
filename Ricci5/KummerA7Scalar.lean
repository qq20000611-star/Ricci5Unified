import Ricci5.KummerA7Envelope
import Ricci5.EntropyReduction

/-! # Scalar minimum and the five-dimensional envelope estimate -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

variable {X ι : Type*} [MeasurableSpace X] {T t s a b C : ℝ} {μ : ℝ → Measure X}
    {R r : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ} {Q : HeatForm X}

theorem kernel_nonneg (d : HeatKernelCalculus T μ R K Q) (i : 0 ≤ s) (j : s < t) (k : t < T)
    (x y : X) : 0 ≤ K s t x y := by
  obtain ⟨m,h,g⟩ := exists_between j
  have l := d.forward_section s (m-s) i (sub_pos.mpr h) (by linarith) y
  have v := (l.slice (m-s) ⟨sub_pos.mpr h,le_rfl⟩).nonneg
  rw [add_sub_cancel] at v
  rw [d.compose _ _ _ i h g k]
  exact integral_nonneg_of_ae (((d.row_nonneg (i.trans h.le) g k x).and v).mono fun _ b =>
    mul_nonneg b.1 b.2)

theorem initial_average {x : X} (g : Integrable (K 0 t x) (μ 0))
    (n : ∀ y, 0 ≤ K 0 t x y) (m : (∫ y, K 0 t x y ∂μ 0) = 1)
    (r₀ : AEStronglyMeasurable (R 0) (μ 0)) (i : ∀ y, R 0 y ∈ Icc a b) :
    (∫ y, K 0 t x y * R 0 y ∂μ 0) ∈ Icc a b := by
  have v := (heat_average_bound g (Eventually.of_forall n) m r₀
    (M:=max (-a) b) fun y => abs_le.mpr
      ⟨neg_le.mp (le_max_of_le_left (neg_le_neg (i y).1)), le_max_of_le_right (i y).2⟩).1
  have p := integral_mono (g.mul_const a) v fun y => mul_le_mul_of_nonneg_left (i y).1 (n y)
  have q := integral_mono v (g.mul_const b) fun y => mul_le_mul_of_nonneg_left (i y).2 (n y)
  rw [integral_mul_const,m,one_mul] at p q
  exact ⟨p,q⟩

theorem lower (d : HeatEvolutionData T μ R r K) (g : HeatKernelCalculus T μ R K Q)
    (i : ∀ y, R 0 y ∈ Icc a b) (v : t ∈ Ico 0 T) (x : X) : a ≤ R t x := by
  rcases v.1.eq_or_lt with e|h
  · exact e ▸ (i x).1
  have n := initial_average (d.kernel_integrable le_rfl h v.2 x) (kernel_nonneg g le_rfl h v.2 x)
    (d.mass_one le_rfl h v.2 x) d.initial_measurable i
  rw [d.duhamel h v.2]
  refine n.1.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_))
  rw [intervalIntegral.integral_of_le h.le,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun s u => integral_nonneg fun y =>
    mul_nonneg (kernel_nonneg g u.1.le u.2 v.2 x y) (sq_nonneg _)

theorem upper [Countable ι] {F : ι → ℝ → X → ℝ} {A B : ι → ℝ}
    (d : HeatEvolutionData T μ R r K) (i : ∀ y, R 0 y ∈ Icc a b) (c : 0 ≤ C)
    (k : ∀ {s t}, 0 ≤ s → s < t → t < T → ∀ x y, K s t x y ∈ Icc 0 (C*(t-s)^(-(5/2):ℝ)))
    (e : Envelopes T μ (fun u y => r u y ^ 2) F A B)
    (sum : Summable fun j => price (A j) (B j))
    (v : t ∈ Ico 0 T) (x : X) :
    R t x ≤ b + 10/3*C^(2/5 : ℝ) * ∑' j, price (A j) (B j) := by
  rcases v.1.eq_or_lt with z|h
  · rw [←z]
    have m : 0 ≤ ∑' j, price (A j) (B j) := tsum_nonneg (fun j => price_nonneg (e.sup_nn j) (e.mass_nn j))
    exact (i x).2.trans (le_add_of_nonneg_right (by positivity))
  have n := initial_average (d.kernel_integrable le_rfl h v.2 x)
    (fun y => (k le_rfl h v.2 x y).1) (d.mass_one le_rfl h v.2 x) d.initial_measurable i
  have l := e.integrated sum (fun _ _ _ => sq_nonneg _) c h v.2.le (fun s => K s t x)
    (fun _ w => d.kernel_integrable w.1.le w.2 v.2 x)
    (fun _ w => d.mass_one w.1.le w.2 v.2 x)
    (fun _ w => Eventually.of_forall fun y => k w.1.le w.2 v.2 x y)
  rw [d.duhamel h v.2]
  refine add_le_add n.2 ((mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

end Ricci5.A7
