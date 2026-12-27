import Ricci5.KummerSchauderCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform patch selection for any class of solution and forcing pairs
with sequential interior estimates on the three rescaled models. The
choice of chart depends only on the background and the marked point. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

/-- On a sequence of moving charts, choose a putative counterexample
only after the sites and domains have become valid. The interior bound at
the limiting center then applies on the shrinking balls. -/
private theorem moving_limit_patch {ν α : ℝ} {Q : BackgroundScale → OneForm → OneForm → Prop}
    {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {e : ℕ → ℝ}
    (shr : Shrinking (geometry ∘ P)) (he : Tendsto e atTop (𝓝 0)) (ep : ∀ n, 0 < e n)
    (bad : ∀ n (A : SchauderPatch), A.valid (P n) (y n) (e n) →
      ∃ u f, Q (P n) u f ∧ ¬ A.estimate (P n) ν α (e n) (e n)⁻¹ u)
    (A : ℕ → SchauderPatch) {p : E} (hx : Tendsto (fun n => (A n).center) atTop (𝓝 p))
    (site : ∀ᶠ n in atTop, (A n).based (P n) (y n))
    (dom : ∀ᶠ n in atTop, closedBall (A n).center (e n) ⊆ (A n).domain (P n))
    (interior : ∀ {φ : ℕ → ℕ} {u f : ℕ → OneForm}, StrictMono φ →
      Shrinking (geometry ∘ (P ∘ φ)) → (∀ n, Q (P (φ n)) (u n) (f n)) →
      InteriorAt p α (fun n => (A (φ n)).read (P (φ n)) ν (u n))) : False := by
  have pos : Tendsto e atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall ep⟩
  have large : Tendsto (fun n => (e n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp pos
  have valid : ∀ᶠ n in atTop, (A n).valid (P n) (y n) (e n) := by
    filter_upwards [site,dom,hx.norm.eventually_lt_const (lt_add_one ‖p‖),
      large.eventually_ge_atTop (‖p‖+1)] with n s d a b
    exact ⟨s,a.le.trans b,d⟩
  obtain ⟨φ,hm,hφ⟩ := extraction_of_frequently_atTop valid.frequently
  choose u f prob fail using fun n => bad (φ n) _ (hφ n)
  have h := interior hm (shr.subseq hm) prob
  obtain ⟨n,hn⟩ := (h.moving (hx.comp hm.tendsto_atTop) (he.comp hm.tendsto_atTop)
    (fun n => ep (φ n))).exists
  exact fail n hn

/-- Sequential estimates at each fixed model point imply one common
radius and bound on the resolution for all sufficiently small backgrounds. -/
theorem uniform_limit_cover (ν α : ℝ) (Q : BackgroundScale → OneForm → OneForm → Prop)
    (cap : ∀ {P : ℕ → BackgroundScale} {u f : ℕ → OneForm}, Shrinking (geometry ∘ P) →
      (∀ n, Q (P n) (u n) (f n)) →
      ∀ b i p, InteriorAt p α (fun n => realCap (P n) (-ν) (u n) b i))
    (flat : ∀ {P : ℕ → BackgroundScale} {u f : ℕ → OneForm}, Shrinking (geometry ∘ P) →
      (∀ n, Q (P n) (u n) (f n)) →
      ∀ p ∈ Exterior.domain, InteriorAt p α (fun n => onCover (u n)))
    (cone : ∀ {P : ℕ → BackgroundScale} {u f : ℕ → OneForm}, Shrinking (geometry ∘ P) →
      (∀ n, Q (P n) (u n) (f n)) →
      ∀ b (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
        Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) →
        ∀ p ∈ punctured, InteriorAt p α (pull r ν (fun n => lifted (u n) b))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ P : BackgroundScale, SmallScale P δ →
      ∀ y : Resolved, ∃ A : SchauderPatch, A.valid P y δ ∧
        ∀ u f, Q P u f → A.estimate P ν α δ δ⁻¹ u := by
  by_contra! bad
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have le (n : ℕ) : d n ≤ 1 :=
    (one_div_le_one_div_of_le one_pos (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (by simp)
  have lim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P small y fail using fun n => bad (d n) (pos n) (le n)
  have shr := shrinking_of_small lim small
  obtain ⟨φ,hm,marks⟩ := classify_sites (P:=P) y shr.cut shr.ratio
  have sh : Shrinking (geometry ∘ (P ∘ φ)) := shr.subseq hm
  have he := lim.comp hm.tendsto_atTop
  have ep (n : ℕ) := pos (φ n)
  have reject := moving_limit_patch (Q:=Q) (ν:=ν) (α:=α) (y:=y ∘ φ)
    sh he ep (fun n => fail (φ n))
  rcases marks with ⟨t,p,conv,reg,site⟩ | ⟨b,i,z,p,conv,site⟩ | ⟨b,i,r,z,p,hr,ht,conv,unit,leadP,site⟩
  · obtain ⟨x,hx,rel⟩ := Exterior.lift_moving conv
    have hp := Exterior.rep_mem reg
    refine reject (fun n => .flat (x n)) hx ?_ (flat_domain sh hp hx he) ?_
    · filter_upwards [rel] with n h
      exact show FlatSite (P (φ n)) (y (φ n)) (wrap (x n)) from h.symm ▸ site n
    · intro ψ u f _ shr' prob
      exact flat shr' prob _ hp
  · have hx := (coord.continuous.tendsto p).comp conv
    refine reject (fun n => .cap b i (z n)) hx (.of_forall site) (cap_domain sh hx he) ?_
    intro ψ u f _ shr' prob
    exact cap shr' prob b i _
  · have hx := (coord.continuous.tendsto p).comp conv
    have hp : coord p ∈ punctured := by
      intro h
      have hz : p = 0 := coord.injective (h.trans (map_zero coord).symm)
      simp [hz,flatNorm] at unit
    refine reject (fun n => .cone b i (r n) (z n)) hx ?_
      (cone_domain i hr (by simpa using leadP) hx he) ?_
    · filter_upwards [ht.eventually_lt_const one_pos,
        hr.eventually_lt_const coreRadius_pos] with n a c
      exact ⟨site n,((div_lt_one (site n).1).mp a).le,c⟩
    · intro ψ u f hψ shr' prob
      exact cone shr' prob b (r ∘ ψ) (hr.comp hψ.tendsto_atTop)
        (fun n => (site (ψ n)).1) (ht.comp hψ.tendsto_atTop) _ hp

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
