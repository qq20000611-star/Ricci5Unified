import Ricci5.KummerInverseVariation
import Ricci5.KummerIteratedBounds

/-! Uniform operator bounds for the full multilinear parameter derivatives
of an inverse. Freezing at the base point removes the order n derivative
of the inverse from the Leibniz sum. No finite dimensional parameter
space or smoothness on a common neighborhood is required. -/
noncomputable section
open Filter Topology ContinuousLinearMap
namespace Ricci5.Kummer.RealGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : E → X →L[ℝ] Y} {u : E}

theorem frechet_frozen_composition {T : E → Y →L[ℝ] X}
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) A u) (ht : ContDiffAt ℝ (⊤ : ℕ∞) T u) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => (A u - A z).comp (T z)) u‖ ≤
      ∑ i : Fin n, (n.choose (i.val+1) : ℝ) * ‖iteratedFDeriv ℝ (i.val+1) A u‖ *
        ‖iteratedFDeriv ℝ (n - (i.val+1)) T u‖ := by
  let D := (fun _ : E => A u) - A
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) D u := contDiffAt_const.sub ha
  obtain ⟨s,hs,ds⟩ := hd.contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨t,ht',dt⟩ := ht.contDiffOn (m:=n) (by simp) (by simp)
  obtain ⟨U,sub,op,hu⟩ := mem_nhds_iff.mp (inter_mem hs ht')
  have h := (compL ℝ Y X Y).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (n:=n) (ds.mono (fun _ hv => (sub hv).1)) (dt.mono (fun _ hv => (sub hv).2))
    op.uniqueDiffOn hu le_rfl (norm_compL_le _ _ _ _)
  simp only [iteratedFDerivWithin_of_isOpen _ op hu,compL_apply] at h
  have shift (k : ℕ) : ‖iteratedFDeriv ℝ (k+1) D u‖ = ‖iteratedFDeriv ℝ (k+1) A u‖ := by
    rw [show D = (fun _ : E => A u) - A from rfl,
      iteratedFDeriv_sub_apply contDiffAt_const (ha.of_le (by simp)),
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,zero_sub,norm_neg]
  have zero : ‖iteratedFDeriv ℝ 0 D u‖ = 0 := by
    rw [norm_iteratedFDeriv_zero]
    simp [D]
  rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose (i+1) : ℝ) *
    ‖iteratedFDeriv ℝ (i+1) A u‖ * ‖iteratedFDeriv ℝ (n - (i+1)) T u‖)]
  rw [Finset.sum_range_succ'] at h
  simp only [shift,zero,mul_zero,zero_mul,add_zero] at h
  exact h

private theorem inverse_recursion {B : ℝ} {M N R : ℕ → ℝ} (hb : R 0 ≤ B)
    (hm : ∀ k, N k ≤ M k) (hr : ∀ k, 0 ≤ R k)
    (ineq : ∀ n : ℕ, n ≠ 0 → R n ≤ |B| *
      ∑ i : Fin n, (n.choose (i.val+1) : ℝ) * N (i.val+1) * R (n - (i.val+1)))
    (n : ℕ) : R n ≤ iteratedSolveCost B M (fun _ => 1) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [iteratedSolveCost]
    by_cases hn : n = 0
    · subst n
      simpa using hb.trans (le_abs_self B)
    refine (ineq n hn).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine le_add_of_nonneg_of_le zero_le_one (Finset.sum_le_sum ?_)
    intro i _
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hm (i.val+1)).trans (le_abs_self _)) (by positivity))
      (ih (n - (i.val + 1)) (by omega)) (hr _) (by positivity)

private theorem positive_jet_of_diff {T U : E → X}
    (ht : ContDiffAt ℝ (⊤ : ℕ∞) T u) (eq : T - (fun _ => T u) =ᶠ[𝓝 u] U)
    {n : ℕ} (hn : n ≠ 0) : iteratedFDeriv ℝ n T u = iteratedFDeriv ℝ n U u := by
  have jet := (eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds
  rw [iteratedFDeriv_sub_apply (i:=n) (ht.of_le (by simp)) (contDiffAt_const (c:=T u)),
    iteratedFDeriv_const_of_ne hn,Pi.zero_apply,sub_zero] at jet
  exact jet

private theorem inverse_difference {f g : X →L[ℝ] Y} (hf : f.IsInvertible) (hg : g.IsInvertible) :
    g.inverse - f.inverse = f.inverse.comp ((f - g).comp g.inverse) := by
  rw [sub_comp,hg.self_comp_inverse,comp_sub,← comp_assoc,hf.inverse_comp_self,
    id_comp,comp_id]

private theorem positive_jet_bound {T : E → X} {R : E → Y} {L : Y →L[ℝ] X} {B : ℝ}
    (ht : ContDiffAt ℝ (⊤ : ℕ∞) T u) (hr : ContDiffAt ℝ (⊤ : ℕ∞) R u)
    (hl : ‖L‖ ≤ |B|) (eq : T - (fun _ => T u) =ᶠ[𝓝 u] L ∘ R)
    {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n T u‖ ≤ |B| * ‖iteratedFDeriv ℝ n R u‖ := by
  rw [positive_jet_of_diff ht eq hn]
  exact (L.norm_iteratedFDeriv_comp_left (n:=n) hr (by simp)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

private theorem left_composition_bound {T : Y →L[ℝ] X} {B : ℝ} (hb : ‖T‖ ≤ B) :
    ‖compL ℝ Y Y X T‖ ≤ |B| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg B) ?_
  intro Z
  rw [compL_apply]
  exact (ContinuousLinearMap.opNorm_comp_le T Z).trans
    (mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) (norm_nonneg _))
private theorem frozen_smooth {T : E → Y →L[ℝ] X}
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) A u) (ht : ContDiffAt ℝ (⊤ : ℕ∞) T u) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (A u - A z).comp (T z)) u := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => A u - A z) u := contDiffAt_const.sub ha
  exact hd.clm_comp ht

variable [CompleteSpace X]

private theorem inverse_frozen_bound {B : ℝ} (h : (A u).IsInvertible)
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) A u) (hb : ‖(A u).inverse‖ ≤ B) {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun z => (A z).inverse) u‖ ≤ |B| *
      ‖iteratedFDeriv ℝ n (fun z => (A u - A z).comp (A z).inverse) u‖ := by
  have ht := InverseVariation.inverse_smooth h ha
  refine positive_jet_bound ht (frozen_smooth ha ht) (left_composition_bound hb) ?_ hn
  filter_upwards [InverseVariation.eventually_invertible h ha.continuousAt] with z hz
  exact inverse_difference h hz

theorem frechet_inverse_bound {B : ℝ} {M : ℕ → ℝ} (h : (A u).IsInvertible)
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) A u) (hb : ‖(A u).inverse‖ ≤ B)
    (hm : ∀ k, ‖iteratedFDeriv ℝ k A u‖ ≤ M k) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => (A z).inverse) u‖ ≤
      iteratedSolveCost B M (fun _ => 1) n := by
  refine inverse_recursion (N:=fun k => ‖iteratedFDeriv ℝ k A u‖)
    (R:=fun k => ‖iteratedFDeriv ℝ k (fun z => (A z).inverse) u‖)
    ?_ hm (fun _ => norm_nonneg _) ?_ n
  · rw [norm_iteratedFDeriv_zero]
    exact hb
  intro k hk
  exact (inverse_frozen_bound h ha hb hk).trans
    (mul_le_mul_of_nonneg_left (frechet_frozen_composition ha (InverseVariation.inverse_smooth h ha) k)
      (abs_nonneg _))

end Ricci5.Kummer.RealGeometry

