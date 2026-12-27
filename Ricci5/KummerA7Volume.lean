import Ricci5.KummerA7Scalar

/-! # Volume growth from the two heat masses by Tonelli -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

variable {X : Type*} [MeasurableSpace X] {T t κ : ℝ} {μ : ℝ → Measure X}
    {R r : ℝ → X → ℝ} {K : ℝ → ℝ → X → X → ℝ} {Q : HeatForm X}

/-- No time measurability of the metric volume as a map into measures is used. -/
theorem slice_volume (g : HeatKernelCalculus T μ R K Q)
    (rep : HeatEvolutionData T μ R r K)
    (low : ∀ u ∈ Ico 0 T, ∀ y, -κ ≤ R u y) (p : 0 < t) (l : t < T)
    [IsFiniteMeasure (μ 0)] [IsFiniteMeasure (μ t)]
    (j : AEMeasurable (Function.uncurry (K 0 t)) ((μ t).prod (μ 0))) :
    (μ t).real univ ≤ Real.exp (κ*t) * (μ 0).real univ := by
  let k (x y : X) := ENNReal.ofReal (K 0 t x y)
  have row (x) : (∫⁻ y, k x y ∂μ 0) = 1 := by
    unfold k
    rw [←ofReal_integral_eq_lintegral_ofReal (rep.kernel_integrable le_rfl p l x)
      (g.row_nonneg le_rfl p l x),rep.mass_one le_rfl p l x,ENNReal.ofReal_one]
  have col (y) : (∫⁻ x, k x y ∂μ t) ≤ ENNReal.ofReal (Real.exp (κ*t)) := by
    have h : (0:ℝ)+t < T := by simpa
    have q := g.forward_section 0 t le_rfl p h y
    have u := (g.forward_mass 0 t le_rfl p h y).bound (κ:=κ) p q.slice
      (fun s i => low _ ⟨by linarith [i.1],by linarith [i.2]⟩)
    have i := q.slice t ⟨p,le_rfl⟩
    simp only [zero_add] at u i
    unfold k
    rw [←ofReal_integral_eq_lintegral_ofReal i.integrable i.nonneg]
    exact ENNReal.ofReal_le_ofReal u
  have z := (lintegral_lintegral_swap (f:=k) (μ:=μ t) (ν:=μ 0) j.ennreal_ofReal).trans_le
    (lintegral_mono col)
  simp only [row,lintegral_const,one_mul] at z
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)).mp
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact z

theorem volume_bound (g : HeatKernelCalculus T μ R K Q)
    (rep : HeatEvolutionData T μ R r K)
    (low : ∀ u ∈ Ico 0 T, ∀ y, -κ ≤ R u y) (n : 0 ≤ κ) (v : t ∈ Ico 0 T)
    [IsFiniteMeasure (μ 0)] [IsFiniteMeasure (μ t)]
    (j : 0 < t → AEMeasurable (Function.uncurry (K 0 t)) ((μ t).prod (μ 0))) :
    (μ t).real univ ≤ Real.exp (κ*T) * (μ 0).real univ := by
  suffices (μ t).real univ ≤ Real.exp (κ*t) * (μ 0).real univ by
    exact this.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left v.2.le n)) measureReal_nonneg)
  rcases v.1.eq_or_lt with e|p
  · simp [←e]
  exact slice_volume g rep low p v.2 (j p)

end Ricci5.A7
