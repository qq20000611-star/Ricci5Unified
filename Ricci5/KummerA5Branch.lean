import Ricci5.KummerA5InnerDerivative

/-! # The selected corrected zeros really are continuous branches at late times -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x y d t m M A : ℝ}

theorem chart_time (e : Errors p b) (c y : ℝ) (h : t ∈ Ioo p.t₀ p.T) :
    ContinuousAt (fun s => chartFn e c (par p s) y) t := by
  let w := fun s => zoom p c (par p s) 1 y
  have g : Continuous (par p) := by unfold par; fun_prop
  have v : Continuous w := by unfold w zoom; fun_prop
  have k (s) (i : s ∈ Ioo p.t₀ p.T) : w s ∈ p.strip := by
    change p.T-par p s^2*1 ∈ p.I
    rw [mul_one,par_time i.2.le]; exact ⟨i.1.le,i.2.le⟩
  have f : Tendsto w (𝓝 t) (𝓝[p.strip] (w t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨v.tendsto _,(eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h)).mono k⟩
  have l := (seed_plus 1 0 (e 0)).forward.cont _ (k t h)
  exact (l.tendsto.comp f).div ((g.tendsto t).pow (p.d 0)) (pow_ne_zero _ (par_pos h.2).ne')

theorem continuous_track (e : Errors p b) (h : t ∈ Ioo p.t₀ p.T) (n : 0 < m)
    (q : ∀ᶠ s in 𝓝 t, RootWindow (chartFn e c (par p s)) x d m) :
    ContinuousAt (fun s => track e c x (par p s)) t := by
  let y := track e c x (par p t)
  have a := q.self_of_nhds.track_spec n
  have l := ((chart_time e c y h).tendsto.abs.div_const m)
  rw [show chartFn e c (par p t) y = 0 from a.2.1,abs_zero,zero_div] at l
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ l
  filter_upwards [q] with s v
  have i := v.track_spec n
  have g := v.slope y a.1 _ i.1
  rw [i.2.1,zero_sub,abs_neg] at g
  rw [Real.dist_eq,le_div_iff₀ n,mul_comm]; exact g

theorem continuous_branches (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (M : ℝ) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ M*A →
      ContinuousAt (rootAt A e c x) t := by
  obtain ⟨δ,m,k,_,n,w⟩ := stable_view a z M
  obtain ⟨t₁,v,y⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((par_lim p).eventually (w _ k le_rfl))
  filter_upwards [Ioo_mem_nhdsLT p.span,Ioo_mem_nhdsLT v] with t h i A j e l
  have g : ∀ᶠ s in 𝓝 t, RootWindow (chartFn (relative A e) c (par p s)) x δ m :=
    by filter_upwards [isOpen_Ioo.mem_nhds i] with s u using (y u _ (relative_bound j l)).1
  have f : Continuous (par p) := by unfold par; fun_prop
  exact continuousAt_const.add (f.continuousAt.mul (continuous_track _ h n g))

theorem root_limit (A : ℝ) (e : Errors p b) (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) :
    Tendsto (rootAt A e c x) (𝓝[<] p.T) (𝓝 c) := by
  have x₀ := (track_tendsto a z (relative A e)).comp (par_lim p)
  simpa only [rootAt,crossing,Function.comp_def,zero_mul,add_zero] using!
    ((tendsto_nhdsWithin_iff.mp (par_lim p)).1.mul x₀).const_add c

end Ricci5.Kummer.Terminal
