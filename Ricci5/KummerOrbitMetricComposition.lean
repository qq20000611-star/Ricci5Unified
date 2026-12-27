import Ricci5.KummerOrbitMetricLift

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


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f g : C2 → E} {Φ : E → F} {D G : ℝ}

theorem JetSize.base (h : JetSize n f G) : LipSize f G := h.bound [] (by simp [Short]) (by simp)

theorem JetSize.comp_sub_smooth (h : JetSize n f G) (e : JetSize n (g-f) D)
    (a : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ Φ (f x))
    (b : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ Φ (g x)) (x) (hx : x ∈ modeBall) :
    ContDiffAt ℝ n (Φ ∘ g - Φ ∘ f) x := by
  have hg : ContDiffAt ℝ n g x := by simpa using (e.smooth x hx).add (h.smooth x hx)
  exact (((b x hx).of_le (by simp)).comp x hg).sub
    (((a x hx).of_le (by simp)).comp x (h.smooth x hx))

theorem JetSize.action_sub (h : JetSize (n+1) f G) (e : JetSize (n+1) (g-f) D)
    (a : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ Φ (f x))
    (b : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ Φ (g x)) (v : C2) :
    EqOn (tangentAction Φ ∘ tangentLift v g - tangentAction Φ ∘ tangentLift v f)
      (along v (Φ ∘ g - Φ ∘ f)) modeBall := by
  intro x hx
  have df := (h.smooth x hx).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g x := by
    simpa using ((e.smooth x hx).differentiableAt (by simp)).add df
  have p := (a x hx).differentiableAt (by simp)
  have q := (b x hx).differentiableAt (by simp)
  rw [along,fderiv_sub (q.comp x dg) (p.comp x df),fderiv_comp x q dg,fderiv_comp x p df]
  rfl

/-- Uniform composition estimates for differences, including the top Lipschitz seminorm. -/
theorem jet_variation [FiniteDimensional ℝ E] (k : ℕ) {K : Set E} (hk : IsCompact K)
    (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x) (gp : 0 ≤ G) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ f g : C2 → E, MapsTo f modeBall K →
      (∀ x ∈ modeBall, ContDiffAt ℝ ∞ Φ (g x)) → JetSize k f G →
      ∀ d ∈ Icc (0:ℝ) δ, JetSize k (g-f) d → JetSize k (Φ ∘ g - Φ ∘ f) (C*d) := by
  induction k generalizing E with
  | zero =>
    obtain ⟨δ,C,dp,cp,est⟩ := variation_bound hk sm gp
    refine ⟨δ,C,dp,cp,?_⟩
    intro f g mem b h d hd e
    refine ⟨h.comp_sub_smooth e (fun _ hx => sm _ (mem hx)) b,?_⟩
    intro l _ len
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    exact est f g mem h.base d hd e.base
  | succ k ih =>
    obtain ⟨δ,C,dp,cp,est⟩ := variation_bound hk sm gp
    have ks := hk.prod (isCompact_closedBall (0:E) G)
    have t (x) (hx : x ∈ K ×ˢ closedBall (0:E) G) :
        ContDiffAt ℝ ∞ (tangentAction Φ) x := action_smooth (sm _ hx.1)
    obtain ⟨ε,L,ep,lp,step⟩ := ih ks t
    refine ⟨min δ ε,max C L,lt_min dp ep,lt_max_of_lt_left cp,?_⟩
    intro f g mem b h d hd e
    have a : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ Φ (f x) := fun _ hx => sm _ (mem hx)
    refine ⟨h.comp_sub_smooth e a b,?_⟩
    intro l hs hl
    cases l with
    | nil =>
      exact (est f g mem h.base d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ e.base).mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.1)
    | cons v l =>
      have hv := hs v (by simp)
      have sub : MapsTo (tangentLift v f) modeBall (K ×ˢ closedBall (0:E) G) := by
        intro x hx
        exact ⟨mem hx,mem_closedBall_zero_iff.mpr
          (h.bound [v] (by simpa [Short] using hv) (by simp) x hx).1⟩
      have z := step _ (tangentLift v g) sub (fun x hx => action_smooth (b x hx))
        (h.lift hv) d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩ (h.lift_sub e hv)
      exact ((z.congr (h.action_sub e a b v)).bound l
        (fun w hw => hs w (by simp [hw])) (by simpa using hl)).mono
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.1)

end Ricci5.Kummer.Forms.IndependentMarking
