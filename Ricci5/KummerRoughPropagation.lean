import Ricci5.KummerRoughShell

/-! Propagation of a strict gap from the centre towards an interior point.
The positive radial power of the inverse squared radius has positive
Laplacian and serves as a barrier on the auxiliary annulus. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatCone
open Hopf

theorem ball_gap {f : Source → ℝ} {b M : ℝ}
    (h : ∀ y, mass y≤b → ContDiffAt ℝ 2 f y)
    (e : ∀ y, mass y≤b → lap f y=0)
    (w : ∀ y, mass y≤b → f y≤M)
    (gap : f 0<M) {x : Source} (xb : mass x<b) : f x<M := by
  by_cases hx : x=0
  · exact hx.symm ▸ gap
  have xp := mass_pos hx
  have bp := xp.trans xb
  let L := (M+f 0)/2
  have hL : f 0<L := by unfold L; linarith
  have lM : L<M := by unfold L; linarith
  have s := (h 0 (by simpa [mass] using! bp.le)).continuousAt
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp (s.eventually_lt_const hL)
  let a := min (r^2) (mass x)/2
  have ha : 0<a := half_pos (lt_min (pow_pos hr _) xp)
  have t : a<min (r^2) (mass x) := half_lt_self (lt_min (pow_pos hr _) xp)
  let p := (-2:ℝ)
  have ap := Real.rpow_pos_of_pos ha p
  let ε := (M-L)/(a^p)
  have he : 0<ε := div_pos (sub_pos.mpr lM) ap
  let g : Source → ℝ := fun y => f y + ε*mass y^p
  have c (y : Source) (hy : y≠0) (yb : mass y≤b) : ContDiffAt ℝ 2 g y :=
    (h y yb).add (contDiffAt_const.mul (radial_smooth p hy))
  have d (y : Source) (hy : y≠0) (yb : mass y≤b) : 0<lap g y := by
    unfold g
    rw [lap_add (h y yb) (contDiffAt_const.mul (radial_smooth p hy)),
      e y yb,zero_add,lap_scale,lap_radial p hy]
    exact mul_pos he (mul_pos (by norm_num [p]) (Real.rpow_pos_of_pos (mass_pos hy) _))
  have inner (y : Source) (hy : mass y=a) : g y≤M+ε*b^p := by
    have r' : Real.sqrt (mass y)<r := (Real.sqrt_lt' hr).mpr (hy.trans_lt (lt_min_iff.mp t).1)
    have hy' : f y<L := hsmall (mem_ball_zero_iff.mpr ((norm_le_sqrt_mass y).trans_lt r'))
    unfold g ε
    rw [hy,div_mul_cancel₀ _ ap.ne']
    have := mul_pos he (Real.rpow_pos_of_pos bp p)
    unfold ε at this
    linarith
  have outer (y : Source) (hy : mass y=b) : g y≤M+ε*b^p := by
    unfold g
    rw [hy]
    exact add_le_add (w y hy.le) le_rfl
  have z := strict_shell ha c d inner outer (x:=x) ⟨(lt_min_iff.mp t).2.le,xb.le⟩
  have m : b^p<mass x^p := Real.rpow_lt_rpow_of_neg xp xb (by norm_num [p])
  unfold g at z
  linarith only [z,mul_lt_mul_of_pos_left m he]

end Ricci5.Kummer.FlatCone
