import Ricci5.KummerOrbitRelativeSeed

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


theorem frameInterior_compact (C d : ℝ) (s : Tip → Bool) : IsCompact (frameInterior C d s) :=
  (isCompact_closedBall _ _).inter_right (isClosed_iInter fun _v => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.dist continuous_id))

theorem frameInterior_admissible {C d : ℝ} (hd : 0 < d) {s : Tip → Bool} {q : Labels}
    (h : q ∈ frameInterior C d s) : q ∈ admissibleFrame s := by
  by_contra bad
  have t : d/2 ≤ dist q q := mem_iInter₂.mp h.2 q bad
  exact (half_pos hd).not_ge (by simpa using t)

theorem frameInterior_mem {C d R : ℝ} (hd : 0 < d) (hr : 0 < R)
    {p u : Labels} (hp : ‖p‖ ≤ C) {s : Tip → Bool} {M : Labels → IndependentMarking}
    (real : ∀ v ∈ ball (0:Labels) d, (M v).Realizes (relativePeriod (R^8) p v) s)
    (hu : u ∈ ball (0:Labels) (d/2)) : p+u ∈ frameInterior C d s := by
  have small := mem_ball_zero_iff.mp hu
  have big : u ∈ ball (0:Labels) d := ball_subset_ball (half_le_self hd.le) hu
  refine ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
    (add_le_add hp (mem_ball_zero_iff.mp big).le)),mem_iInter₂.mpr ?_⟩
  intro v bad
  by_contra! h
  have fit : v-p ∈ ball (0:Labels) d := by
    rw [mem_ball_zero_iff,← dist_eq_norm]
    have t := dist_triangle v (p+u) p
    rw [dist_eq_norm (p+u) p,add_sub_cancel_left] at t
    have close : dist v (p+u) < d/2 := lt_of_not_ge h
    linarith only [close,small,t]
  have ok := (frame_realization hr (real _ fit)).1
  rw [add_sub_cancel] at ok
  exact bad ok

theorem finite_uniform_rate {ι : Type} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ P i B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∃ b ≤ B, P i b := by
  choose b bp bd using h
  obtain ⟨C,hC⟩ := (finite_range b).bddAbove
  exact ⟨max 0 C,le_max_left _ _,fun i =>
    ⟨b i,(hC (mem_range_self i)).trans (le_max_right _ _),bd i⟩⟩

def paramRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Labels → C2 → E) (u v : Labels) (x : C2) :=
  fderiv ℝ (fun w => X w x) u v

theorem compact_param_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Labels × E)} (cp : IsCompact K) {F : Labels × E → ℝ}
    (sm : ∀ z ∈ K, ContDiffAt ℝ ∞ F z) (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (p u v : Labels) (o : E) (A : C2 →L[ℝ] E),
      ‖v‖ ≤ 1 → (∀ w, ‖w‖ ≤ 1 → ‖A w‖ ≤ 1) →
      ∀ x, (p+u,o+A x) ∈ K → ∀ (X : Labels → C2 → ℝ),
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = F (p+w,o+A y)) →
      ∀ l, Short l → l.length ≤ n → ‖jetList l (paramRate X u v) x‖ ≤ G := by
  have ds : ∀ z ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ F) z :=
    fun z hz => (sm z hz).fderiv_right (by simp)
  obtain ⟨G,gp,bd⟩ := compact_affine_jets cp n ds
  refine ⟨G,gp,?_⟩
  intro p u v o A hv ha x hx X eq l hs hl
  let L := (0 : C2 →L[ℝ] Labels).prod A
  let g := fun y => (p+u,o)+L y
  have ge (y) : g y = (p+u,o+A y) := by simp [g,L]
  have m : g x ∈ K := (ge x).symm ▸ hx
  have sg : ContDiff ℝ ∞ g := contDiff_const.add L.contDiff
  let T := ContinuousLinearMap.apply ℝ ℝ (v,(0:E))
  have e : paramRate X u v =ᶠ[𝓝 x] T ∘ (fderiv ℝ F ∘ g) := by
    have ev := ((sm _ m).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [eq,sg.continuous.continuousAt.eventually ev] with y hy hm
    rw [ge] at hm
    have d := (hm.differentiableAt (by simp)).hasFDerivAt.comp u
      (((hasFDerivAt_id (𝕜:=ℝ) u).const_add p).prodMk (hasFDerivAt_const (o+A y) u))
    rw [paramRate,Function.comp_apply,Function.comp_apply,ge]
    exact DFunLike.congr_fun (d.congr_of_eventuallyEq hy).fderiv v
  rw [(jet_germ l e).self_of_nhds,jet_linear l T ((ds _ m).comp x sg.contDiffAt)]
  have hL (w) (hw : ‖w‖ ≤ 1) : ‖L w‖ ≤ 1 := by
    simp [L,Prod.norm_def,ha w hw]
  have a : ‖(v,(0:E))‖ ≤ 1 := by simp [Prod.norm_def,hv]
  exact ((jetList l (fderiv ℝ F ∘ g) x).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) a).trans (bd _ L hL x m l hs hl))


theorem compact_rate_model {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : Set Labels} (cq : IsCompact Q) {K : Set (E × C2)} (cp : IsCompact K)
    (F : Labels × E × C2 → H) (sm : ∀ x ∈ Q ×ˢ K, ContDiffAt ℝ ∞ F x)
    {U : Set H} (cu : IsCompact U) (B : H → ℝ) (sb : ∀ x ∈ U, ContDiffAt ℝ ∞ B x)
    (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (p u v : Labels), p+u ∈ Q → ‖v‖ ≤ 1 →
      ∀ (e : E) (o : C2) {θ : ℝ}, θ ∈ Ioc (0:ℝ) (1/64) →
      ∀ x, (e,zoom o θ θ x) ∈ K → F (p+u,e,zoom o θ θ x) ∈ U →
      ∀ X : Labels → C2 → ℝ,
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = B (F (p+w,e,zoom o θ θ y))) →
      ∀ l, Short l → l.length ≤ n → ‖jetList l (paramRate X u v) x‖ ≤ G := by
  have cf : ContinuousOn F (Q ×ˢ K) := fun x hx => (sm x hx).continuousAt.continuousWithinAt
  have cs := cf.preimage_isClosed_of_isClosed (cq.prod cp).isClosed cu.isClosed
  have hk : IsCompact ((Q ×ˢ K) ∩ F ⁻¹' U) :=
    (cq.prod cp).of_isClosed_subset cs inter_subset_left
  obtain ⟨G,gp,est⟩ := compact_param_rate hk (F:=B ∘ F)
    (fun x hx => (sb _ hx.2).comp x (sm _ hx.1)) n
  refine ⟨G,gp,?_⟩
  intro p u v hq hv e o θ ht x hx hm X eq
  let A := (0 : C2 →L[ℝ] E).prod (stretchMap θ θ)
  have small (w : C2) (hw : ‖w‖ ≤ 1) : ‖A w‖ ≤ 1 := by
    have t : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    change ‖((0:E),stretchMap θ θ w)‖ ≤ 1
    simpa [Prod.norm_def] using stretch_bound t t hw
  have add (y) : (e,o) + A y = (e,zoom o θ θ y) := by simp [A,zoom]
  apply est p u v (e,o) A hv small x _ X
  · simpa only [Function.comp_apply,add] using eq
  · rw [add]
    exact ⟨⟨hq,hx⟩,hm⟩

end Ricci5.Kummer.Forms.IndependentMarking
