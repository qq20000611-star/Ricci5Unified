import Ricci5.KummerB3Half

/-! # A polarized identity for arbitrary positive period graphs -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}

structure Frame (P : Submodule ℝ H) (e : I → H) (k : J → H) (G : End H)
    (u : Matrix I J ℝ) (A : I → H) (B : J → H) : Prop where
  adjoint : ∀ v w, ⟪G v,w⟫ = ⟪v,G w⟫
  plus : Half P e k G u A
  minus : Half P k e G uᵀ B

variable {G F : End H} {u v : Matrix I J ℝ} {A C : I → H} {B D : J → H}

theorem Half.cross (h : Half P e k G u A) (g : Half P k e F vᵀ D) (i : I) (j : J) :
    ⟪G (A i),D j⟫ = u i j - v i j := by
  rw [against_class (h.harmonic i).2 (g.harmonic j).1,row,inner_sub_right,h.other,inner_sum]
  simp [real_inner_smul_right,h.own]

theorem Frame.polarize (h : Frame P e k G u A B) (g : Frame P e k F v C D) (i : I) (j : J) :
    v i j-u i j = (1/2:ℝ)*⟪(F-G) (A i),D j⟫ := by
  rw [_root_.sub_apply,inner_sub_left,h.plus.cross g.minus,g.adjoint,real_inner_comm]
  have a := g.minus.cross (v := uᵀ) (by rw [transpose_transpose]; exact h.plus) j i
  rw [a,transpose_apply,transpose_apply]
  ring

variable {t : ℝ} {G : ℝ → End H} {u : ℝ → Matrix I J ℝ}
  {A : I → ℝ → H} {B : J → ℝ → H}

/-- Germ of the graph in a fixed L² space. -/
def Germ (P : Submodule ℝ H) (e : I → H) (k : J → H) (G : ℝ → End H)
    (u : ℝ → Matrix I J ℝ) (A : I → ℝ → H) (B : J → ℝ → H) (t : ℝ) :=
  ∀ᶠ s in 𝓝 t, Frame P e k (G s) (u s) (fun i => A i s) (fun j => B j s)

theorem Germ.differential (h : Germ P e k G u A B t)
    (ell : ∀ᶠ s in 𝓝 t, Elliptic (G s)) (d : HasDerivAt G F t) (i : I) (j : J) :
    HasDerivAt (fun s => u s i j) ((1/2:ℝ)*⟪F (A i t),B j t⟫) t := by
  unfold Germ at h
  have hb := half_continuous (u := fun s => (u s)ᵀ) (A := B) d.continuousAt
    (h.mono (fun _ hs => hs.minus)) ell j
  have da : HasDerivAt (fun s => G s (A i t)) (F (A i t)) t := by
    simpa using d.clm_apply (hasDerivAt_const t (A i t))
  have hd := (hasDerivAt_iff_tendsto_slope.mp da).inner (𝕜 := ℝ)
    (hb.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hd.const_mul (1/2:ℝ)).congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  simp only [slope_def_field,slope_def_module, real_inner_smul_left]
  rw [h.self_of_nhds.polarize hs i j,_root_.sub_apply]
  ring

theorem Germ.at_center (h : Germ P e k G u A B t) (one : G t = 1)
    (d : HasDerivAt G F t) (i : I) (j : J) :
    HasDerivAt (fun s => u s i j) ((1/2:ℝ)*⟪F (A i t),B j t⟫) t := by
  apply h.differential _ d
  have c := d.continuousAt.sub (continuousAt_const (y := (1 : End H)))
  have r : ∀ᶠ s in 𝓝 t, ‖G s-1‖ < 1/2 := c.norm (gt_mem_nhds (show ‖G t-1‖ < 1/2 by rw [one,sub_self,norm_zero]; norm_num))
  exact r.mono fun _ a => elliptic_near a

theorem Germ.tested_rate (h : Germ P e k G u A B t) (one : G t = 1)
    {C : ℝ → End H} (d : ∀ᶠ s in 𝓝 t, HasDerivAt G (-(G s*C s)) s) (i : I) (j : J) :
    (fun s => deriv (fun r => u r i j) s) =ᶠ[𝓝 t] tested G C (A i) (B j) := by
  have c := d.self_of_nhds.continuousAt.sub (continuousAt_const (y := (1 : End H)))
  have r : ∀ᶠ s in 𝓝 t, ‖G s-1‖ < 1/2 := c.norm (gt_mem_nhds (show ‖G t-1‖ < 1/2 by rw [one,sub_self,norm_zero]; norm_num))
  have el : ∀ᶠ s in 𝓝 t, Elliptic (G s) := r.mono fun _ a => elliptic_near a
  unfold Germ at h
  filter_upwards [eventually_eventually_nhds.mpr h,eventually_eventually_nhds.mpr el,d]
    with s hs e ds
  rw [(Germ.differential (A := A) (B := B) (u := u) hs e ds i j).deriv]
  change 1/2 * ⟪-(G s (C s (A i s))),B j s⟫ = _
  rw [inner_neg_left,tested]
  ring

end Ricci5.Kummer.Projection.Graph
