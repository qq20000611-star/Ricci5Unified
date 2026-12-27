import Ricci5.KummerConeRadialLaplacian
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Parabolic comparison on a finite annular cylinder in the lifted flat
limit models. The top time face is included; only the initial and spatial
faces prescribe boundary values. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.FlatHeat
open Hopf FlatCone

abbrev Point := ℝ × ℝ × Source
abbrev Field := Point → ℝ

def box (s T Z a b : ℝ) : Set Point := Icc s T ×ˢ (Icc (-Z) Z ×ˢ (mass ⁻¹' Icc a b))

def operator (c : ℝ) (f : Field) (t z : ℝ) (x : Source) :=
  deriv (fun τ => f (τ,z,x)) t-c*deriv (deriv (fun y => f (t,y,x))) z-
    lap (fun y => f (t,z,y)) x

private theorem compact_box (s T Z a b : ℝ) : IsCompact (box s T Z a b) := by
  apply isCompact_Icc.prod (isCompact_Icc.prod _)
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

theorem past_derivative {g : ℝ → ℝ} {s t : ℝ} (hs : s<t)
    (hg : DifferentiableAt ℝ g t) (hm : ∀ u∈Icc s t,g u≤g t) : 0≤deriv g t := by
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(0:ℝ)))
    (hasDerivAt_iff_tendsto_slope_left_right.mp hg.hasDerivAt).1
  filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (Ioi_mem_nhds hs) : Ioi s∈𝓝[<] t)] with u hu hsu
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm u ⟨le_of_lt hsu,le_of_lt hu⟩)) (sub_nonpos.mpr (le_of_lt hu))

theorem strict_comparison {s T Z a b c : ℝ} (hc : 0≤c) {f : Field}
    (con : ContinuousOn f (box s T Z a b))
    (boundary : ∀ p∈box s T Z a b, p.1=s ∨ p.2.1= -Z ∨ p.2.1=Z ∨
      mass p.2.2=a ∨ mass p.2.2=b → f p≤0)
    (strict : ∀ t∈Ioc s T, ∀ z∈Ioo (-Z) Z, ∀ x : Source, mass x∈Ioo a b →
      DifferentiableAt ℝ (fun τ => f (τ,z,x)) t ∧ ContinuousAt (fun y => f (t,y,x)) z ∧
      ContDiffAt ℝ 2 (fun y => f (t,z,y)) x ∧ operator c f t z x<0) :
    ∀ p∈box s T Z a b, f p≤0 := by
  intro p hp
  by_contra! pos
  obtain ⟨⟨t,z,x⟩,hm,top⟩ := (compact_box s T Z a b).exists_isMaxOn ⟨p,hp⟩ con
  have above := pos.trans_le (top hp)
  have off := mt (boundary (t,z,x) hm) above.not_ge
  have time : t∈Ioc s T := ⟨lt_of_le_of_ne hm.1.1 (fun h => off (Or.inl h.symm)),hm.1.2⟩
  have space : z∈Ioo (-Z) Z := ⟨lt_of_le_of_ne hm.2.1.1 (fun h => off (Or.inr (Or.inl h.symm))),
    lt_of_le_of_ne hm.2.1.2 (fun h => off (Or.inr (Or.inr (Or.inl h))))⟩
  have shell : mass x∈Ioo a b := ⟨lt_of_le_of_ne hm.2.2.1 (fun h => off (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))),
    lt_of_le_of_ne hm.2.2.2 (fun h => off (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩
  obtain ⟨dt,cz,sx,neg⟩ := strict t time z space x shell
  have timeSign := past_derivative time.1 dt (fun τ hτ => top (show (τ,z,x)∈box s T Z a b from
    ⟨⟨hτ.1,hτ.2.trans time.2⟩,hm.2⟩))
  have zmax : IsLocalMax (fun y => f (t,y,x)) z := by
    filter_upwards [isOpen_Ioo.mem_nhds space] with y hy
    exact top (show (t,y,x)∈box s T Z a b from ⟨hm.1,⟨hy.1.le,hy.2.le⟩,hm.2.2⟩)
  have xmax : IsLocalMax (fun y => f (t,z,y)) x := by
    filter_upwards [mass_smooth.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds shell)] with y hy
    exact top (show (t,z,y)∈box s T Z a b from ⟨hm.1,hm.2.1,⟨hy.1.le,hy.2.le⟩⟩)
  have axial := mul_nonpos_of_nonneg_of_nonpos hc (line_second_nonpos zmax cz)
  have normal := lap_nonpos_at_max sx xmax
  unfold operator at neg
  linarith

end Ricci5.Kummer.FlatHeat
