import Ricci5.KummerOrbitMetricFamily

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

def LipSize (f : C2 → E) (D : ℝ) : Prop :=
  ∀ x ∈ modeBall, ‖f x‖ ≤ D ∧ ∀ y ∈ modeBall, ‖f x - f y‖ ≤ D * dist x y

omit [NormedSpace ℝ E] in
theorem LipSize.mono {f : C2 → E} {D C : ℝ} (h : LipSize f D) (e : D ≤ C) : LipSize f C :=
  fun x hx => ⟨(h x hx).1.trans e,fun y hy =>
    ((h x hx).2 y hy).trans (mul_le_mul_of_nonneg_right e dist_nonneg)⟩

omit [NormedSpace ℝ E] in
theorem LipSize.neg {f : C2 → E} {D : ℝ} (h : LipSize f D) : LipSize (-f) D := by
  intro x hx
  simp only [Pi.neg_apply,norm_neg,neg_sub_neg,norm_sub_rev (f _) (f x)]
  exact h x hx

theorem compact_rate [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K)
    {Φ : E → F} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ x ∈ cthickening δ K,
      DifferentiableAt ℝ Φ x ∧ ‖fderiv ℝ Φ x‖ ≤ L ∧
      ∀ y ∈ cthickening δ K, ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ L * ‖x-y‖ := by
  let U := {x | ContDiffAt ℝ 2 Φ x}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 Φ x from hx).eventually (by simp)
  obtain ⟨δ,dp,sub⟩ := hk.exists_cthickening_subset_open op (fun x hx => (sm x hx).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞))
  have ct (x) (hx : x ∈ cthickening δ K) : ContDiffAt ℝ 1 (fderiv ℝ Φ) x :=
    (show ContDiffAt ℝ 2 Φ x from sub hx).fderiv_right (by norm_num)
  have lip : LocallyLipschitzOn (cthickening δ K) (fderiv ℝ Φ) := by
    intro x hx
    obtain ⟨k,s,hs,h⟩ := (ct x hx).exists_lipschitzOnWith
    exact ⟨k,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  have ks := hk.cthickening (r:=δ)
  obtain ⟨k,hk'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ks lip
  obtain ⟨J,j⟩ := ks.exists_bound_of_continuousOn (f:=fderiv ℝ Φ)
    (fun x hx => (ct x hx).continuousAt.continuousWithinAt)
  refine ⟨δ,max J (k+1),dp,lt_max_of_lt_right (by positivity),?_⟩
  intro x hx
  refine ⟨(show ContDiffAt ℝ 2 Φ x from sub hx).differentiableAt (by norm_num),
    le_max_of_le_left (j x hx),?_⟩
  intro y hy
  rw [←dist_eq_norm,←dist_eq_norm]
  exact (hk'.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (by simp)) dist_nonneg)


theorem variation_bound [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K)
    {Φ : E → F} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x) {G : ℝ} (gp : 0 ≤ G) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ f g : C2 → E, MapsTo f modeBall K →
      LipSize f G → ∀ d ∈ Icc (0:ℝ) δ, LipSize (g-f) d →
        LipSize (Φ ∘ g - Φ ∘ f) (C*d) := by
  obtain ⟨ε,L,ep,lp,bd⟩ := compact_rate hk sm
  refine ⟨min ε 1,L*(G+2),lt_min ep one_pos,by positivity,?_⟩
  intro f g mem hf d hd he
  obtain ⟨de,du⟩ := le_min_iff.mp hd.2
  let w := g-f
  let z (x : C2) (t : ℝ) := f x + t • w x
  let r (x : C2) (t : ℝ) := fderiv ℝ Φ (z x t) (w x)
  have tnorm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2
  have inside {x : C2} (hx : x ∈ modeBall) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      z x t ∈ cthickening ε K := by
    apply mem_cthickening_of_dist_le _ _ _ _ (mem hx)
    unfold z; rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tnorm ht)).trans ((he x hx).1.trans de)
  have der {x : C2} (hx : x ∈ modeBall) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => Φ (z x u)) (r x t) t := by
    have e : HasDerivAt (z x) (w x) t := by
      simpa [z] using ((hasDerivAt_id t).smul_const (w x)).const_add (f x)
    exact (bd _ (inside hx ht)).1.hasFDerivAt.comp_hasDerivAt t e
  have z0 (x) : z x 0 = f x := by simp [z]
  have z1 (x) : z x 1 = g x := by simp [z,w]
  intro x hx
  constructor
  · have m : ‖Φ (z x 1) - Φ (z x 0)‖ ≤ L*d := by
      apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=fun t => Φ (z x t))
        (fun t ht => (der hx t ht).hasDerivWithinAt)
      intro t ht
      exact ((fderiv ℝ Φ (z x t)).le_opNorm (w x)).trans
        (mul_le_mul (bd _ (inside hx (Ico_subset_Icc_self ht))).2.1 (he x hx).1 (norm_nonneg _) lp.le)
    rw [z1,z0] at m
    exact m.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right lp.le (by linarith)) hd.1)
  intro y hy
  have m : ‖(Φ (z x 1)-Φ (z y 1)) - (Φ (z x 0)-Φ (z y 0))‖ ≤ L*(G+2)*d*dist x y := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=fun t => Φ (z x t)-Φ (z y t))
      (fun t ht => ((der hx t ht).sub (der hy t ht)).hasDerivWithinAt)
    intro t ht'
    have ht := Ico_subset_Icc_self ht'
    have hxy : ‖z x t-z y t‖ ≤ (G+1)*dist x y := by
      unfold z; rw [add_sub_add_comm,←smul_sub,add_mul,one_mul]
      apply (norm_add_le _ _).trans
      refine add_le_add ((hf x hx).2 y hy) ?_
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tnorm ht)).trans
        (((he x hx).2 y hy).trans (mul_le_of_le_one_left dist_nonneg du))
    let A := fderiv ℝ Φ (z x t)
    let B := fderiv ℝ Φ (z y t)
    have ab := (bd _ (inside hx ht)).2.2 _ (inside hy ht)
    change ‖A (w x) - B (w y)‖ ≤ _
    rw [show A (w x) - B (w y) = (A-B) (w x) + B (w x-w y) by
      rw [_root_.sub_apply,map_sub];abel]
    refine (norm_add_le _ _).trans ((add_le_add ((A-B).le_opNorm _) (B.le_opNorm _)).trans ?_)
    refine (add_le_add (mul_le_mul (ab.trans (mul_le_mul_of_nonneg_left hxy lp.le))
      (he x hx).1 (norm_nonneg _) (by positivity))
      (mul_le_mul (bd _ (inside hy ht)).2.1 ((he x hx).2 y hy) (norm_nonneg _) lp.le)).trans ?_
    exact le_of_eq (by ring)
  rw [z1,z1,z0,z0,sub_sub_sub_comm] at m
  exact m

end Ricci5.Kummer.Forms.IndependentMarking
