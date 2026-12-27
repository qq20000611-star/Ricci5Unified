import Ricci5.MovingCapMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Energy uniqueness for the three projected moments on a circle of any
positive circumference. The heat speed may depend on time and may vanish.
Only the interior of the physical time strip satisfies the equation. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace Ricci5.PeriodMoments

/-- The energy derivative on a full material circle, with cancellation of
both endpoint terms. The time derivative need only exist on the open strip. -/
theorem periodic_energy_derivative {u ut uz uzz : ℝ → ℝ → ℝ} {t₀ T t c L : ℝ}
    (hL : 0<L) (ht : t∈Ioo t₀ T) (a : ℝ)
    (hu : Continuous u.uncurry) (hut : Continuous ut.uncurry)
    (hz : ∀ z, HasDerivAt (u t) (uz t z) z) (hzz : ∀ z, HasDerivAt (uz t) (uzz t z) z)
    (hczz : Continuous (uzz t))
    (hd : ∀ τ∈Ioo t₀ T, ∀ z, HasDerivAt (fun s => u s z) (ut τ z) τ)
    (hper : Function.Periodic (u t) L) (hperz : Function.Periodic (uz t) L)
    (hheat : ∀ z, ut t z=c*uzz t z) :
    HasDerivAt (fun τ => ∫ z in a..a+L, (u τ z)^2)
      (-2*c*∫ z in a..a+L, (uz t z)^2) t := by
  have hab : a≤a+L := by linarith
  have cu (τ : ℝ) : Continuous (u τ) := hu.comp (continuous_const.prodMk continuous_id)
  have cut (τ : ℝ) : Continuous (ut τ) := hut.comp (continuous_const.prodMk continuous_id)
  have cz : Continuous (uz t) := continuous_iff_continuousAt.mpr fun z => (hzz z).continuousAt
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  have hprod : Continuous (fun p : ℝ × ℝ => 2*u p.1 p.2*ut p.1 p.2) :=
    (continuous_const.mul hu).mul hut
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s:=Icc t₀ T ×ˢ Icc a (a+L)) hprod.continuousOn
  have energy := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun τ z => (u τ z)^2) (F':=fun τ z => 2*u τ z*ut τ z)
    (bound:=fun _ => B) (μ:=volume) (a:=a) (b:=a+L) (Metric.ball_mem_nhds t hε)
    (Eventually.of_forall fun τ => ((cu τ).pow 2).aestronglyMeasurable)
    (((cu t).pow 2).intervalIntegrable a (a+L))
    (((continuous_const.mul (cu t)).mul (cut t)).aestronglyMeasurable)
    (Eventually.of_forall fun z hz τ hτ => hB (τ,z)
      ⟨⟨(hball hτ).1.le,(hball hτ).2.le⟩,
        Ioc_subset_Icc_self ((uIoc_of_le hab) ▸ hz)⟩)
    (intervalIntegrable_const)
    (Eventually.of_forall fun z _ τ hτ => by
      simpa using! (hd τ (hball hτ) z).pow 2)).2
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=a) (b:=a+L) (cu t).continuousOn cz.continuousOn (fun z _ => hz z)
    (fun z _ => hzz z) (cz.intervalIntegrable ..) (hczz.intervalIntegrable ..)
  rw [hper a,hperz a,sub_self,zero_sub] at ibp
  have integ : (∫ z in a..a+L, 2*u t z*ut t z)= -2*c*∫ z in a..a+L, (uz t z)^2 := by
    conv_lhs => arg 1; ext z; rw [hheat]; ring_nf
    simp_rw [show ∀ z, u t z* c*uzz t z*2=(2*c)*(u t z*uzz t z) by intro z; ring]
    simp only [sq,intervalIntegral.integral_const_mul,ibp]
    ring
  rwa [integ] at energy

theorem periodic_heat_zero {u ut uz uzz : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {t₀ T L : ℝ}
    (hL : 0<L) (hu : Continuous u.uncurry) (hut : Continuous ut.uncurry)
    (hsp : ∀ t∈Ioo t₀ T, ∀ z, HasDerivAt (u t) (uz t z) z)
    (hsp2 : ∀ t∈Ioo t₀ T, ∀ z, HasDerivAt (uz t) (uzz t z) z)
    (hczz : ∀ t∈Ioo t₀ T, Continuous (uzz t))
    (htime : ∀ t∈Ioo t₀ T, ∀ z, HasDerivAt (fun τ => u τ z) (ut t z) t)
    (hper : ∀ t∈Ioo t₀ T, Function.Periodic (u t) L)
    (hc : ∀ t∈Ioo t₀ T, 0≤c t) (hheat : ∀ t∈Ioo t₀ T, ∀ z, ut t z=c t*uzz t z)
    (hinit : ∀ z, u t₀ z=0) : ∀ t∈Icc t₀ T, ∀ z, u t z=0 := by
  intro t ht a
  have hab : a<a+L := by linarith
  let E := fun τ => ∫ z in a..a+L, (u τ z)^2
  have ce : Continuous E := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun τ z => (u τ z)^2) (by exact hu.pow 2) _ _
  have hperz (τ : ℝ) (hτ : τ∈Ioo t₀ T) : Function.Periodic (uz τ) L := by
    intro z
    have d : HasDerivAt (u τ) (uz τ (z+L)) z := by
      simpa only [Function.comp_def,id_eq,mul_one,hper τ hτ _] using
        (hsp τ hτ (z+L)).comp z ((hasDerivAt_id z).add_const L)
    exact d.unique (hsp τ hτ z)
  have dec : AntitoneOn E (Icc t₀ T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun τ => -2*c τ*∫ z in a..a+L, (uz τ z)^2)
      (convex_Icc _ _) ce.continuousOn
    · rw [interior_Icc]
      intro τ hτ
      exact (periodic_energy_derivative hL hτ a hu hut (hsp τ hτ) (hsp2 τ hτ) (hczz τ hτ)
        htime (hper τ hτ) (hperz τ hτ) (hheat τ hτ)).hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      have hs := intervalIntegral.integral_nonneg (μ:=volume) hab.le
        (f:=fun z => (uz τ z)^2) (fun z _ => sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hc τ hτ]) hs
  have start : E t₀=0 := by simp [E,hinit]
  have bound : E t≤0 := (dec ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1).trans_eq start
  by_contra hn
  have cu : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
  have positive := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => (0:ℝ)) (g:=fun z => (u t z)^2) hab continuousOn_const (cu.pow 2).continuousOn
    (fun z _ => sq_nonneg _) ⟨a,⟨le_rfl,hab.le⟩,sq_pos_of_ne_zero hn⟩
  have hpos : 0<E t := by simpa [E] using positive
  exact (not_lt_of_ge bound) hpos

end Ricci5.PeriodMoments
