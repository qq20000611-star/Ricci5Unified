import Ricci5.KummerConeRadialLaplacian

/-! A strict comparison on closed Euclidean annuli, including a
small-radius barrier for singularities milder than the fundamental solution. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatCone
open Hopf

theorem norm_le_sqrt_mass (x : Source) : ‖x‖ ≤ Real.sqrt (mass x) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (component_le_mass x i)

theorem shell_compact (a b : ℝ) : IsCompact (mass ⁻¹' Icc a b) := by
  apply (isCompact_closedBall (0 : Source) (Real.sqrt b)).of_isClosed_subset
    (isClosed_Icc.preimage mass_smooth.continuous)
  exact fun x hx => mem_closedBall_zero_iff.mpr
    ((norm_le_sqrt_mass x).trans (Real.sqrt_le_sqrt hx.2))

theorem strict_shell {f : Source → ℝ} {a b L : ℝ} (ha : 0<a)
    (s : ∀ y, y≠0 → mass y≤b → ContDiffAt ℝ 2 f y)
    (d : ∀ y, y≠0 → mass y≤b → 0<lap f y)
    (inner : ∀ y, mass y=a → f y≤L) (outer : ∀ y, mass y=b → f y≤L)
    {x : Source} (hx : mass x∈Icc a b) : f x≤L := by
  have nz {y : Source} (hy : mass y∈Icc a b) : y≠0 :=
    fun e => (ha.trans_le hy.1).ne' ((mass_eq_zero_iff y).mpr e)
  obtain ⟨z,hz,hm⟩ := (shell_compact a b).exists_isMaxOn ⟨x,hx⟩
    (fun y hy => (s y (nz hy) hy.2).continuousAt.continuousWithinAt)
  apply (show f x≤f z from hm hx).trans
  rcases hz.1.eq_or_lt with h|h
  · exact inner z h.symm
  rcases hz.2.eq_or_lt with k|k
  · exact outer z k
  have m : IsLocalMax f z := by
    filter_upwards [(isOpen_Ioo.preimage mass_smooth.continuous).mem_nhds
      (show z∈mass ⁻¹' Ioo a b from ⟨h,k⟩)] with y hy
    exact hm (show y∈mass ⁻¹' Icc a b from ⟨hy.1.le,hy.2.le⟩)
  exact False.elim ((d z (nz hz) k.le).not_ge (lap_nonpos_at_max (s z (nz hz) k.le) m))

theorem small_power {s d ε : ℝ} (hs : s<d) (hd : d<0) (he : 0<ε) (C L : ℝ) :
    ∃ a : ℝ, 0<a ∧ ∀ r : ℝ, 0<r → r<a → C*r^d + (-ε)*r^s ≤ L := by
  have ht : Tendsto (fun r : ℝ => C*r^(d-s)-L*r^(-s)) (𝓝 0) (𝓝 0) := by
    have hd' := sub_pos.mpr hs
    have hs' := neg_pos.mpr (hs.trans hd)
    simpa [Real.zero_rpow hd'.ne',Real.zero_rpow hs'.ne'] using!
      (((continuous_const (y:=C)).mul (Real.continuous_rpow_const hd'.le)).sub
        ((continuous_const (y:=L)).mul (Real.continuous_rpow_const hs'.le))).continuousAt
        (x:=0) |>.tendsto
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp (ht.eventually_lt_const he)
  refine ⟨a,ha,?_⟩
  intro r hr h'
  have b : C*r^(d-s)-L*r^(-s)<ε :=
    h (by simpa [dist_eq_norm,Real.norm_eq_abs,abs_of_pos hr] using! h')
  have c := mul_lt_mul_of_pos_right b (Real.rpow_pos_of_pos hr s)
  rw [sub_mul,mul_assoc,mul_assoc,← Real.rpow_add hr,← Real.rpow_add hr,
    sub_add_cancel,neg_add_cancel,Real.rpow_zero,mul_one] at c
  linarith

end Ricci5.Kummer.FlatCone
