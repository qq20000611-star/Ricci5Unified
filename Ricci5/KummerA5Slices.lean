import Ricci5.KummerA5Slice

/-! # Almost every physical lag admits a genuine spatial integral -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {f : Fn} {u : Point} {j : ℕ} {h b : ℝ}

theorem Tempered.positive_slice (a : Tempered (lifted p f)) (s : u ∈ p.strip)
    (j : ℕ) (d : 0 < b) :
    ∀ᵐ h ∂volume.restrict (past p u), share p b h ≠ 0 → Integrable (integrand p f u j h) := by
  have m := a.reweight_int u d j
  rw [Measure.volume_eq_prod ℝ E] at m
  have q := p.speed
  have i := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (show p.a/b^2 ≠ 0 by positivity)).ae m.prod_right_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (past p u) from measurableSet_Ioc),
    ae_restrict_of_ae i] with h v k
  intro l
  have e : h = b^2/p.a*(p.a/b^2*h) := by field_simp
  have z : cut (p.a/b^2*h) ≠ 0 := by
    intro w
    apply l
    rw [div_mul_eq_mul_div] at w
    rw [share,w,zero_div]
  rw [funext (integrand_reweight p f u j v.1)]
  exact packet_axis_integrable _ s v d z e k

theorem Tempered.slices (a : Tempered (lifted p f)) (s : u ∈ p.strip) (j : ℕ) :
    ∀ᵐ h ∂volume.restrict (past p u), Integrable (integrand p f u j h) := by
  have i := ae_all_iff.mpr (fun n => a.positive_slice s j (level_pos p n))
  filter_upwards [ae_restrict_mem (show MeasurableSet (past p u) from measurableSet_Ioc),i]
    with h v k
  have q : p.a*h ≤ p.length := mul_le_mul_of_nonneg_left
    (v.2.trans (sub_le_sub s.2 (le_refl p.t₀))) p.speed.le
  by_contra w
  have e (n : ℕ) : share p (level p n) h = 0 := by_contra fun y => w (k n y)
  have z := (share_sum v.1 q).tsum_eq
  simp [e] at z

end Ricci5.Kummer.Terminal
