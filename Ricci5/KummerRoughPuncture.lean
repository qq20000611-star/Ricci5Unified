import Ricci5.KummerRoughShell

/-! At a deleted point the maximum is controlled by the outer sphere.
At a regular point a strict gap propagates to the entire open ball. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatCone
open Hopf

theorem puncture_bound {f : Source → ℝ} {b C d L : ℝ} (hd : -1<d) (hd' : d<0)
    (h : ∀ y, y≠0 → mass y≤b → ContDiffAt ℝ 2 f y)
    (e : ∀ y, y≠0 → mass y≤b → lap f y=0)
    (w : ∀ y, y≠0 → mass y≤b → f y≤C*mass y^d)
    (outer : ∀ y, mass y=b → f y≤L)
    {x : Source} (hx : x≠0) (xb : mass x≤b) : f x≤L := by
  by_contra! bad
  let s := (d-1)/2
  have hs : -1<s := by unfold s; linarith
  have hsd : s<d := by unfold s; linarith
  have hs' := hsd.trans hd'
  have pos := Real.rpow_pos_of_pos (mass_pos hx) s
  let ε := (f x-L)/(2*mass x^s)
  have he : 0<ε := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨r,hr,hsmall⟩ := small_power hsd hd' he C L
  let a := min r (mass x)/2
  have ha : 0<a := half_pos (lt_min hr (mass_pos hx))
  have ha' : a<min r (mass x) := half_lt_self (lt_min hr (mass_pos hx))
  let g : Source → ℝ := fun y => f y + (-ε)*mass y^s
  have c (y : Source) (hy : y≠0) (yb : mass y≤b) : ContDiffAt ℝ 2 g y :=
    (h y hy yb).add (contDiffAt_const.mul (radial_smooth s hy))
  have l (y : Source) (hy : y≠0) (yb : mass y≤b) : 0<lap g y := by
    unfold g
    rw [lap_add (h y hy yb) (contDiffAt_const.mul (radial_smooth s hy)),
      e y hy yb,zero_add,lap_scale,lap_radial s hy]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr he)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hs')
        (by linarith)) (Real.rpow_pos_of_pos (mass_pos hy) _))
  have t := lt_min_iff.mp ha'
  have inner (y : Source) (hy : mass y=a) : g y≤L := by
    have v : 0<mass y := hy.symm ▸ ha
    have nz : y≠0 := fun z => v.ne' ((mass_eq_zero_iff y).mpr z)
    exact (add_le_add (w y nz (hy.le.trans (t.2.le.trans xb))) le_rfl).trans
      (hsmall _ v (hy.trans_lt t.1))
  have u (y : Source) (hy : mass y=b) : g y≤L :=
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le)
      (Real.rpow_nonneg (mass_nonneg y) _))).trans (outer y hy)
  have z := strict_shell ha c l inner u (x:=x) ⟨t.2.le,xb⟩
  dsimp [g,ε] at z
  field_simp [pos.ne'] at z
  linarith

end Ricci5.Kummer.FlatCone
