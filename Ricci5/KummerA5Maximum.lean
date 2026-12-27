import Ricci5.KummerA5Lower
import Ricci5.KummerA2Extrema
import Mathlib.Algebra.Order.ToIntervalMod

/-! # The circle maximum principle in physical time, including the terminal slice -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {f g : Fn} {u : Point} {U V : Jet} {b M : ℝ}

theorem circle_repr (x : ℝ) : ∃ y ∈ Icc (-Real.pi) Real.pi,
    ∃ i : ℤ, y + i • (2*Real.pi) = x := by
  have a : 0 < 2 * Real.pi := by positivity
  refine ⟨toIcoMod a (-Real.pi) x,?_,_,toIcoMod_add_toIcoDiv_zsmul a (-Real.pi) x⟩
  have q := toIcoMod_mem_Ico a (-Real.pi) x
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at q
  exact Ico_subset_Icc_self q

theorem periodic.maximum (a : periodic p f) (s : ContinuousOn f p.strip) :
    ∃ v ∈ p.strip, ∀ y ∈ p.strip, f y ≤ f v := by
  let D := p.I ×ˢ Icc (-Real.pi) Real.pi
  have sub : D ⊆ p.strip := fun _ h => h.1
  have i : (p.t₀,0) ∈ D := ⟨p.first,by constructor <;> linarith [Real.pi_pos]⟩
  have k : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨v,h,m⟩ := k.exists_isMaxOn ⟨_,i⟩ (s.mono sub)
  refine ⟨v,sub h,?_⟩
  rintro ⟨t,x⟩ j
  obtain ⟨y,l,n,rfl⟩ := circle_repr x
  exact ((a t j).zsmul n y).trans_le (m (show (t,y) ∈ D from ⟨j,l⟩))

theorem time_at_max {f : ℝ → ℝ} {t : ℝ} (d : p.t₀ < t) (e : t ≤ p.T)
    (a : HasDerivWithinAt f b p.I t) (m : ∀ s ∈ p.I, f s ≤ f t) : 0 ≤ b := by
  have j : 𝓝[<] t ≤ 𝓝[p.I \ {t}] t := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT d] with s h
    exact ⟨⟨h.1.le,h.2.le.trans e⟩,h.2.ne⟩
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp a).mono_left j)
  filter_upwards [Ioo_mem_nhdsLT d] with s h
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (m s ⟨h.1.le,h.2.le.trans e⟩))
    (sub_nonpos.mpr h.2.le)

theorem space_at_max (h : Classical p U) (s : u ∈ p.strip)
    (m : ∀ x, U .v (u.1,x) ≤ U .v u) : U .zz u ≤ 0 := by
  let g (i : Slot) (x : ℝ) := U i (u.1,u.2+x)
  have a (x) : HasDerivAt (g .v) (g .z x) x := by
    simpa only [g,mul_one] using!
      (h.space _ s (u.2+x)).comp x ((hasDerivAt_id' x).const_add u.2)
  have b : HasDerivAt (g .z) (U .zz u) 0 := by
    simpa only [g,mul_one,add_zero,Prod.mk.eta] using!
      (h.second _ s (u.2+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add u.2)
  exact AxisHeat.maximum_second (fun x => by simpa only [g,add_zero,Prod.mk.eta] using! m (u.2+x)) a b

theorem maximum (h : Classical p U) (a : periodic p (U .v)) (c : ContinuousOn (U .v) p.strip)
    (i : ∀ x, U .v (p.t₀,x) ≤ 0) (e : ∀ z ∈ p.strip, heat p U z ≤ 0)
    (j : u ∈ p.strip) : U .v u ≤ 0 := by
  by_contra! r
  have d : p.t₀ < u.1 := lt_of_le_of_ne j.1 (fun q => r.not_ge (by
    simpa only [q,Prod.mk.eta] using i u.2))
  let b := U .v u / (2*(u.1-p.t₀))
  have l : 0 < b := div_pos r (by linarith)
  let f (y : Point) := U .v y - b*(y.1-p.t₀)
  have k : 0 < f u := by
    have : 0 < u.1-p.t₀ := by linarith
    dsimp only [f,b]; field_simp; linarith
  have t : periodic p f := fun t s x => by simp only [f,a t s x]
  obtain ⟨v,g,m⟩ := t.maximum (c.sub ((continuous_const.mul
    (continuous_fst.sub continuous_const)).continuousOn))
  have z := k.trans_le (m u j)
  have q : p.t₀ < v.1 := lt_of_le_of_ne g.1 (by
    intro eq
    have o := i v.2
    rw [eq,Prod.mk.eta] at o
    dsimp only [f] at z; rw [eq,sub_self,mul_zero,sub_zero] at z; linarith)
  have w := space_at_max h g (fun x => by
    have j₁ := m (v.1,x) g; dsimp only [f] at j₁; linarith)
  have tt : 0 ≤ U .t v - b := by
    apply time_at_max (f:=fun y => f (y,v.2)) q g.2 _ (fun s p => m _ p)
    simpa only [f,mul_one,Prod.mk.eta] using!
      (h.time _ _ g).sub ((((hasDerivAt_id' v.1).sub_const p.t₀).const_mul b).hasDerivWithinAt)
  have op := e v g
  unfold heat at op
  linarith [mul_nonpos_of_nonneg_of_nonpos p.speed.le w]

end Ricci5.Kummer.Terminal
