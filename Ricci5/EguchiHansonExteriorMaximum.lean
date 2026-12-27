import Ricci5.KummerConeRadialLaplacian

/-! Exterior maximum principle and a sharp first decay improvement on
the four-dimensional flat cover. Radius is normalized so that the
initial sphere has squared radius one. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf

private theorem compact_shell (a b : ℝ) : IsCompact (mass ⁻¹' Icc a b) := by
  apply (isCompact_closedBall (0 : Source) (|b|+1)).of_isClosed_subset
    (isClosed_Icc.preimage mass_smooth.continuous)
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤|b|+1)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  have hu : mass x≤b := hx.2
  have hv := component_le_mass x i
  constructor <;> nlinarith [le_abs_self b,abs_nonneg b,sq_nonneg (x i+1),sq_nonneg (x i-1)]


def VanishesAbove (f : Source → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ x, R≤mass x → f x≤ε

theorem comparison {f w l : Source → ℝ} (hl : Continuous l)
    (sf : ∀ x, 1≤mass x → ContDiffAt ℝ 2 f x)
    (sw : ∀ x, 1≤mass x → ContDiffAt ℝ 2 w x)
    (dec : VanishesAbove f)
    (pos : ∀ x, 1≤mass x → 0≤l x → 0≤w x)
    (sphere : ∀ x, mass x=1 → 0≤l x → f x≤w x)
    (face : ∀ x, 1≤mass x → l x=0 → f x≤w x)
    (strict : ∀ x, 1<mass x → 0<l x → lap w x<lap f x)
    (x : Source) (hx : 1≤mass x) (lx : 0≤l x) : f x≤w x := by
  let g := fun y => f y+(-1:ℝ)*w y
  by_contra! fail
  have p : 0<g x := by unfold g; linarith
  obtain ⟨R,hR⟩ := dec (g x/2) (half_pos p)
  let S := mass ⁻¹' Icc 1 (max R (mass x)) ∩ l ⁻¹' Ici 0
  have hs : IsCompact S := (compact_shell _ _).inter_right (isClosed_Ici.preimage hl)
  have mem : x∈S := ⟨⟨hx,le_max_right _ _⟩,lx⟩
  have reg (y) (hy : 1≤mass y) : ContDiffAt ℝ 2 g y :=
    (sf y hy).add (contDiffAt_const.mul (sw y hy))
  obtain ⟨z,hz,mx⟩ := hs.exists_isMaxOn ⟨x,mem⟩ (fun y hy => (reg _ hy.1.1).continuousAt.continuousWithinAt)
  have big : 0<g z := p.trans_le (mx mem)
  have high : w z<f z := by unfold g at big; linarith
  have mz : 1<mass z := lt_of_le_of_ne hz.1.1 (fun e => high.not_ge (sphere z e.symm hz.2))
  have lz : 0<l z := lt_of_le_of_ne hz.2 (fun e => high.not_ge (face z hz.1.1 e.symm))
  have lm : IsLocalMax g z := by
    filter_upwards [mass_smooth.continuous.continuousAt.eventually (lt_mem_nhds mz),
      hl.continuousAt.eventually (lt_mem_nhds lz)] with y my ly
    by_cases r : mass y≤max R (mass x)
    · exact mx (show y∈S from ⟨⟨le_of_lt my,r⟩,le_of_lt ly⟩)
    · have beyond : R≤mass y := (le_max_left _ _).trans (le_of_not_ge r)
      have le : g y≤g x := by
        change 1<mass y at my
        change 0<l y at ly
        have b := hR y beyond
        change f y+(-1:ℝ)*w y≤g x
        linarith [pos y my.le ly.le]
      exact le.trans (mx mem)
  have ne := lap_nonpos_at_max (reg _ mz.le) lm
  rw [show g=(fun y => f y+(-1:ℝ)*w y) from rfl,
    lap_add (sf _ mz.le) (contDiffAt_const.mul (sw _ mz.le)),lap_scale] at ne
  linarith [strict _ mz lz]

end Ricci5.Kummer.FlatCone.Exterior
