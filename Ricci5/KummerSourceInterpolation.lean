import Ricci5.KummerPhysicalProblem

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interpolation on the source tests. Splitting at a fixed fraction
of the cube radius gives a common estimate even for arbitrarily small
windows. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Concentration.Physical
open FibreWeight Schauder

private theorem scaled_difference_iff {h w d a b γ : ℝ} (hh : 0 < h) (hw : 0 < w) (hd : 0 ≤ d) :
    a ≤ b / (w * h^γ) * d^γ ↔ w * a ≤ b * (d / h)^γ := by
  have hp := Real.rpow_pos_of_pos hh γ
  rw [Real.div_rpow hd hh.le,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (mul_pos hw hp),le_div_iff₀ hp,← mul_assoc,mul_comm a w]

/-- A threshold for the relative separation of the sample points.
At larger separations the two weighted value tests suffice. -/
theorem SourceCharts.interpolate {P : BackgroundScale} {ν α β M ε δ : ℝ} {u : OneForm}
    (high : SourceCharts P ν β u M) (ha : 0 < α) (hab : α < β) (hm : 0 ≤ M)
    (he : 0 < ε) (hd : 0 < δ) (small : M * δ^(β-α) ≤ ε)
    (vals : ∀ c h, 0 < h → h ≤ 1 → Admissible P h c → ∀ j, ∀ x ∈ closedBall (0:E) h,
      rowWeight (-(ν+1)) h c * |sourceValues P ν u c j x| ≤ min ε (ε * δ^α / 2)) :
    SourceCharts P ν α u ε := by
  intro c h hh h1 ok j
  have hw := rowWeight_pos (-(ν+1)) hh c
  have b := vals c h hh h1 ok j
  constructor
  · intro x hx
    rw [le_div_iff₀ hw,mul_comm]
    exact (b x hx).trans (min_le_left _ _)
  intro x hx y hy
  apply (scaled_difference_iff hh hw (norm_nonneg _)).mpr
  let t := ‖x-y‖ / h
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hh.le
  rcases le_total t δ with near | far
  · have diff := (scaled_difference_iff hh hw (norm_nonneg _)).mp
      ((high c h hh h1 ok j).2 x hx y hy)
    have scale : M * t^(β-α) ≤ ε := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht near (sub_nonneg.mpr hab.le)) hm).trans small
    apply diff.trans
    change M * t^β ≤ ε * t^α
    have power : t^(β-α) * t^α = t^β := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact (ha.trans hab).ne'),sub_add_cancel]
    simpa only [mul_assoc,power] using mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg ht α)
  · have range : ε * δ^α ≤ ε * t^α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le far ha.le) he.le
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hw.le)
    rw [mul_add]
    exact le_trans (add_le_add ((b x hx).trans (min_le_right _ _))
      ((b y hy).trans (min_le_right _ _))) (by rw [add_halves]; exact range)

theorem source_interpolate_weighted {P : BackgroundScale} {ν α β M : ℝ} {u : ℕ → OneForm}
    (ha : 0 < α) (hab : α < β) (hm : 0 ≤ M) (high : ∀ n, SourceCharts P ν β (u n) M)
    (zero : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ c h, 0 < h → h ≤ 1 → Admissible P h c →
      ∀ j, ∀ x ∈ closedBall (0:E) h, rowWeight (-(ν+1)) h c * |sourceValues P ν (u n) c j x| ≤ ε)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, SourceCharts P ν α (u n) ε := by
  have hp := sub_pos.mpr hab
  have small : Tendsto (fun t : ℝ => M * t^(β-α)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((Real.continuousAt_rpow_const (0:ℝ) (β-α) (Or.inr hp.le)).tendsto.const_mul M)
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp (small.eventually_lt_const he)
  have hd := half_pos hr
  have scale : M * (r/2)^(β-α) < ε := near (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hd]
    exact half_lt_self hr)
  filter_upwards [zero (min ε (ε * (r/2)^α / 2)) (by positivity)] with n hn
  exact (high n).interpolate ha hab hm he hd scale.le hn

theorem source_interpolate {P : BackgroundScale} {ν α β M : ℝ} {u : ℕ → OneForm}
    (lo : 0 < ν) (ha : 0 < α) (hab : α < β) (hm : 0 ≤ M)
    (high : ∀ n, SourceCharts P ν β (u n) M)
    (zero : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ c h, 0 < h → h ≤ 1 → Admissible P h c →
      ∀ j, ∀ x ∈ closedBall (0:E) h, |sourceValues P ν (u n) c j x| ≤ ε)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, SourceCharts P ν α (u n) ε := by
  refine source_interpolate_weighted ha hab hm high ?_ ε he
  intro η hη
  filter_upwards [zero η hη] with n hn c h hh h1 ok j x hx
  have w : rowWeight (-(ν+1)) h c ≤ 1 := by
    cases c <;> first | exact le_rfl | exact Real.rpow_le_one hh.le h1 (by linarith)
  exact (mul_le_of_le_one_left (abs_nonneg _) w).trans (hn c h hh h1 ok j x hx)

end Ricci5.Kummer.Concentration.Physical
