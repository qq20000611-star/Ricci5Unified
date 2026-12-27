import Ricci5.KummerExteriorDescent
import Ricci5.KummerExteriorWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A physical bound implies the required growth in each punctured
uniformising ball. The limit has inversion symmetry and hence is zero. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone LocalMetric LocalMetric.ShiftedSlice ChartCompactness
namespace Exterior
variable {a e : ℕ → ℝ} {ν M c : ℝ} {m : ℕ → Source → Mat} {u : ℕ → Torus → Source}
  {v : Source → Source}


theorem limit_bound (ha : Tendsto a atTop (𝓝 0)) (B : Bounds a ν M e m u)
    (h : FlatRoughLimit domain c m (upstairs u) v) {t : Torus} (ht : t ∈ regularPart) :
    FibreWeight.base (quotientPoint t) ^ (ν/2) *
      Dilation.dualLength (flatMetric c (rep t)) (down v t) ≤ M := by
  have w := factor_limit ha (t:=fun _ => t) tendsto_const_nhds ht ν
  have l := h.length (x:=fun _ => rep t) (rep_mem ht) tendsto_const_nhds
  apply le_of_tendsto (w.mul l)
  filter_upwards [B (rep t) (rep_mem ht)] with n hn
  exact (show factor (a n) ν t * Dilation.dualLength (m n (rep t)) (u n (wrap (rep t))) ≤ M by
    simpa only [wrap_rep] using! hn.1)

theorem limit_zero (hc : 0<c) (lo : 0<ν) (hi : ν<2)
    (ha : Tendsto a atTop (𝓝 0)) (B : Bounds a ν M e m u)
    (h : FlatRoughLimit domain c m (upstairs u) v)
    (odd : ∀ n t, t∈regularPart → u n (-t) = -u n t) {x : Source} (hx : x∈domain) :
    v x = 0 := by
  rw [← down_eq h hx]
  refine torus_rough_zero hc lo hi (b:=down v) (fun _ _ ht => down_regular h ht)
    (fun _ _ ht => down_equation h hc ht) ?_ (fun t ht => down_odd h odd ht) hx
  intro b
  refine ⟨Real.sqrt c*M,?_⟩
  filter_upwards [base_tip b,off_at_tip b] with y hy reg
  intro hn
  have l := limit_bound ha B h (reg hn)
  rw [hy] at l
  exact norm_decay hc hn l

theorem no_peak (hc : 0<c) (lo : 0<ν) (hi : ν<2)
    (ha : Tendsto a atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (B : Bounds a ν M e m u)
    (flat : FlatControl domain c m) (reg : OpenC2Bounds domain (upstairs u))
    (odd : ∀ n t, t∈regularPart → u n (-t) = -u n t)
    {x : ℕ → Source} {p : Source} (hp : p∈domain) (hx : Tendsto x atTop (𝓝 p))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, factor (a n) ν (wrap (x n)) *
      Dilation.dualLength (m n (x n)) (upstairs u n (x n)) < ε := by
  have H : FlatRoughData domain c m (upstairs u) := B.data ha he flat reg
  by_contra hn
  obtain ⟨φ,hφ,L⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,v,hψ,g⟩ := (H.subseq hφ).extract hc domain_open ⟨p,hp⟩
  have hm := hφ.comp hψ
  have t := hm.tendsto_atTop
  have eq := limit_zero hc lo hi (ha.comp t) (B.subseq hm) g (fun n => odd _) hp
  have len := g.marked_zero hp (hx.comp t) eq
  have w := (factor_limit ha ((continuous_wrap.tendsto p).comp hx) hp ν).comp t
  have z := w.mul len
  rw [mul_zero] at z
  exact hε.not_ge (ge_of_tendsto z (Eventually.of_forall fun n => not_lt.mp (L (ψ n))))

end Exterior
end Ricci5.Kummer.FlatHodge
