import Ricci5.KummerConeRoughData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Intermediate scale in B2. The physical source bound tends to zero.
No growth hypothesis on the limit field is required. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatCone
open Hopf LocalMetric LocalMetric.ShiftedSlice
open ChartCompactness
namespace Blowup
variable {a r e : ℕ → ℝ} {ν M c ρ : ℝ} {m : ℕ → Source → Mat}
  {u : ℕ → Source → Source} {v : Source → Source} {φ : ℕ → ℕ}

theorem limit_zero (hρ : 0<ρ) (hc : 0<c) (lo : 0<ν) (hi : ν<2)
    (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0<r n)
    (ha : Tendsto (fun n => a n/r n) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, Bounds ρ (a n) ν M (e n) (m n) (u n))
    (h : FlatRoughLimit punctured c (zoom r m) (pull r ν u) v)
    {p : Source} (hp : p≠0) : v p=0 := by
  refine FlatHodge.punctured_cone_rough_zero hc lo hi h.reg h.eqn
    (C:=Real.sqrt c*M) ?_ hp
  intro x hx
  apply norm_decay hc hx
  have w := weight_limit ha hx (x:=fun _ => x) tendsto_const_nhds ν
  have t := h.length (x:=fun _ => x) hx tendsto_const_nhds
  exact le_of_tendsto (w.mul t) ((at_fixed_point hρ hr rp hb hx).mono fun _ hn => hn.1)

theorem no_peak (hρ : 0<ρ) (hc : 0<c) (lo : 0<ν) (hi : ν<2)
    (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0<r n)
    (ha : Tendsto (fun n => a n/r n) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, Bounds ρ (a n) ν M (e n) (m n) (u n))
    (flat : FlatControl punctured c (zoom r m))
    (reg : OpenC2Bounds punctured (pull r ν u))
    {x : ℕ → Source} {p : Source} (hp : p≠0) (hx : Tendsto x atTop (𝓝 p))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, weight (a n) ν (r n • x n) *
      Dilation.dualLength (m n (r n • x n)) (u n (r n • x n)) < ε := by
  have H := to_flat hρ hr rp ha he hb flat reg
  by_contra hn
  obtain ⟨φ,hφ,B⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,v,hψ,g⟩ := (H.subseq hφ).extract hc punctured_open punctured_ne
  let θ := φ ∘ ψ
  have t := (hφ.comp hψ).tendsto_atTop
  have eq := limit_zero (a:=a ∘ θ) (r:=r ∘ θ) (e:=e ∘ θ) (m:=m ∘ θ) (u:=u ∘ θ)
    hρ hc lo hi (hr.comp t) (fun n => rp _) (ha.comp t) (t.eventually hb) g hp
  have len := g.marked_zero hp (hx.comp t) eq
  have w := (weight_limit ha hp hx ν).comp t
  have z := w.mul len
  rw [mul_zero] at z
  apply hε.not_ge
  refine ge_of_tendsto z (Eventually.of_forall fun n => ?_)
  exact (not_lt.mp (B (ψ n))).trans_eq
    (length_scale (rp (θ n)) (a (θ n)) ν (m (θ n)) (u (θ n)) (x (θ n))).symm

end Blowup

end Ricci5.Kummer.FlatCone
