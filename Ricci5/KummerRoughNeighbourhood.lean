import Ricci5.KummerCoreArithmetic
import Ricci5.KummerFrameOriginal
import Ricci5.KummerPhysicalLocalSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Moving points suffice to test that an equation holds on a fixed
neighbourhood for all large indices. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

theorem fixed_neighbourhood {m : ℕ → R → Mat} {v w : ℕ → R → R}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x : ℕ → R, Tendsto x atTop (𝓝 p) →
      ∀ᶠ n in atTop, roughOne (m (φ n)) (v (φ n)) (x n) = w (φ n) (x n)) :
    EquationAt p m v w := by
  unfold EquationAt
  simp only [eventually_atTop]
  by_contra! bad
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<e n := by dsimp [e]; positivity
  choose φ hφ x hx ne using fun n => bad (e n) (pos n) n
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have lim : Tendsto x atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => mem_closedBall.mp (hx n))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,hn⟩ := (h φ ht x lim).exists
  exact ne n hn

theorem small_radius {a : ℕ → ℝ} {y : ℕ → R} (ha : Tendsto a atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 p)) :
    ∀ᶠ n in atTop, CapHodgeScale.linear (a n) (coord.symm (y n)) ∈ affineDomain := by
  have h := (radiusSq_continuous.comp coord.symm.continuous).continuousAt.tendsto.comp hy
  have small : Tendsto (fun n => (a n)^2*radiusSq (coord.symm (y n))) atTop (𝓝 0) := by
    simpa only [comp_def,zero_pow (by decide : 2≠0),zero_mul] using! (ha.pow 2).mul h
  filter_upwards [small.eventually_lt_const core_sq_pos] with n hn
  change radiusSq (CapScale.dilate (a n) (coord.symm (y n)))<_
  rwa [CapScale.dilate_radius]

theorem shell_radius {r : ℕ → ℝ} {y : ℕ → R} (hr : Tendsto r atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 p)) :
    ∀ᶠ n in atTop, Hopf.mass (r n • y n)<coreRadius^2 := by
  have m := FlatCone.mass_smooth.continuous.continuousAt.tendsto.comp hy
  have small : Tendsto (fun n => Hopf.mass (r n • y n)) atTop (𝓝 0) := by
    simpa only [comp_def,FlatCone.Blowup.mass_scale,zero_pow (by decide : 2≠0),zero_mul] using! (hr.pow 2).mul m
  exact small.eventually_lt_const (by core_bound)

end Physical
end Ricci5.Kummer.Concentration
