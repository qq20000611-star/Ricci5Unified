import Ricci5.KummerRadialProfile

/-! A smooth scalar truncation with slope in [0,1] and a uniform additive error. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.Radial

def slopeCut (L x : ℝ) := x - ∫ t in (0:ℝ)..x, cutoff (t/L)

theorem slopeCut_deriv (L x : ℝ) :
    HasDerivAt (slopeCut L) (1 - cutoff (x/L)) x := by
  have c : Continuous (fun t => cutoff (t/L)) := cutoff_smooth.continuous.comp
    (continuous_id.div_const _)
  exact (hasDerivAt_id' x).sub (intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable 0 x) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt)

theorem slopeCut_smooth (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (slopeCut L) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (slopeCut_deriv L x).differentiableAt, ?_⟩
  rw [show deriv (slopeCut L) = fun x => 1 - cutoff (x/L) from
    funext (fun x => (slopeCut_deriv L x).deriv)]
  exact contDiff_const.sub (cutoff_smooth.comp (contDiff_id.div_const _))

theorem slopeCut_vanish {L x : ℝ} (hl : 0 < L) (hx : x ≤ L) : slopeCut L x = 0 := by
  have e : EqOn (fun t => cutoff (t/L)) (fun _ => (1:ℝ)) (uIcc 0 x) := by
    intro t ht
    exact cutoff_inner ((div_le_one hl).mpr (ht.2.trans (max_le hl.le hx)))
  rw [slopeCut, intervalIntegral.integral_congr e, intervalIntegral.integral_const]
  simp

theorem slopeCut_bounds {L x : ℝ} (hl : 0 < L) (hx : 0 ≤ x) :
    0 ≤ slopeCut L x ∧ slopeCut L x ≤ x ∧ x ≤ slopeCut L x + 2*L := by
  let f := fun t => cutoff (t/L)
  have c : Continuous f := cutoff_smooth.continuous.comp (continuous_id.div_const _)
  have b (y : ℝ) (hy : 0 ≤ y) : (∫ t in (0:ℝ)..y, f t) ≤ y := by
    have h := intervalIntegral.integral_mono_on (g := fun _ => (1:ℝ)) (μ := volume) hy
      (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun t _ => cutoff_le_one _)
    simpa using h
  have lo := intervalIntegral.integral_nonneg (f := f) (μ := volume) hx (fun _ _ => cutoff_nonneg _)
  change 0 ≤ x - (∫ t in (0:ℝ)..x, f t) ∧ _
  refine ⟨sub_nonneg.mpr (b x hx),sub_le_self x lo,?_⟩
  suffices e : (∫ t in (0:ℝ)..x, f t) ≤ 2*L by
    unfold slopeCut
    unfold f at e
    linarith
  rcases le_total x (2*L) with h|h
  · exact (b x hx).trans h
  have z : EqOn f (fun _ => (0:ℝ)) (uIcc (2*L) x) := by
    rw [uIcc_of_le h]
    exact fun t ht => cutoff_outer ((le_div_iff₀ hl).mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (2*L))
    (c.intervalIntegrable _ x), intervalIntegral.integral_congr z]
  simpa using b (2*L) (by positivity)

end Ricci5.Kummer.Radial
