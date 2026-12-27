import Ricci5.KummerCapPhysicalChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The forcing is measured in the original chart with the radius of
the point on the resolved Kummer surface, before taking a limit. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup

variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {ν : ℝ}
  {m : ℕ → Bool → R → Mat} {e : ℕ → ℝ}

def ForcingBound (P : BackgroundScale) (ν : ℝ) (u : OneForm) (b : Tip)
    (m : Bool → R → Mat) (e : ℝ) : Prop :=
  ∀ i (f : affineDomain), (fourth P.a (chartParam b i f))^((ν+2)/4) *
    Dilation.dualLength (m i (coord f.val))
      (roughOne (m i) (original u b i) (coord f.val)) ≤ e

theorem scale_le_radius (Q : BackgroundScale) (y : Resolved) (hν : 0<ν) :
    Q.a^(ν+2) ≤ (fourth Q.a y)^((ν+2)/4) := by
  have le : Q.a^4 ≤ fourth Q.a y := le_add_of_nonneg_right (sq_nonneg _)
  have h := Real.rpow_le_rpow (pow_nonneg Q.ha.le 4) le (by positivity : 0≤(ν+2)/4)
  rw [← Real.rpow_natCast_mul Q.ha.le] at h
  norm_num at h
  rwa [show (4:ℝ)*((ν+2)/4)=ν+2 by ring] at h

theorem residual (hν : 0<ν) (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, ForcingBound (P n) ν (u n) (b n) (m n) (e n)) (i : Bool) (x : R) :
    Tendsto (fun n => Dilation.dualLength (rescale (P n) (m n i) x)
      (roughOne (rescale (P n) (m n i)) (realCap (P n) (-ν) (u n) (b n) i) x)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ he
  filter_upwards [hf, cap_eventually_in_domain ha (coord.symm x)] with n hn hdom
  let f : affineDomain := ⟨_,hdom⟩
  have eq : coord f.val = point (stretch (P n).a) x := by
    change coord (CapHodgeScale.linear (P n).a (coord.symm x)) = _
    rw [coord_dilate,ContinuousLinearEquiv.apply_symm_apply]
  have force := hn i f
  rw [eq] at force
  rw [(lengths (P n) ν (u n) (b n) i (m n i) x).2]
  exact (mul_le_mul_of_nonneg_right (scale_le_radius (P n) (chartParam (b n) i f) hν)
    (Real.sqrt_nonneg _)).trans force

end CapBlowup

end Ricci5.Kummer.Concentration
