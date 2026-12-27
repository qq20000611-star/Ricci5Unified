import Ricci5.KummerA5CrossingLaw
import Ricci5.KummerA5SystemTheory
import Ricci5.KummerA5SmoothCoefficients

/-! # A5 — the single-event inverse and robustness of the paired crossing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- All late-time assertions here are for arbitrary corrections in X. Neither
the parabolic system nor any parity of the reaction matrix enters the proof. -/
structure SingleEvent (p : Params) : Prop extends HeatTheory p .one where
  weak : ∀ ε : ℝ, 0 < ε → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ {f M}, CircleL1 p ε f M → WeakTaylor p f η (C * charge p f M)
  traces : ∀ x, Terminal.seed p .one 1 0 .v (p.T,x) = (1-Real.cos x)^p.m ∧
    Terminal.seed p .one 1 1 .v (p.T,x) = Real.sin x * (1-Real.cos x)^p.m
  roots : (rootsH p.a p.n).card = 2*p.m
  inner : ∀ e : Errors p .one, ∀ D, ∀ᶠ t in 𝓝[<] p.T, ∀ z ∈ segment 0 (D*par p t),
    0 < mag (corrected 1 e) (t,z)
  minimum : ∀ e : Errors p .one, ∀ D, (∀ x ∈ rootsH p.a p.n, |x| ≤ D) →
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T,
      MinRate p (corrected 1 e) 1 t (segment 0 (D*par p t)) m C
  crossings : ∀ x ∈ rootsH p.a p.n, ∀ M : ℝ, 0 ≤ M → CrossingLaw p .one 0 x M
  signed : ∀ x ∈ rootsH p.a p.n,
    slopeAt p .one 0 x = (1/2:ℝ)^p.m * deriv (H p.a (2*p.m)) x ∧
    heightAt p .one 0 x = (1/2:ℝ)^p.m * H p.a (2*p.m+1) x ∧
    slopeAt p .one 0 x ≠ 0 ∧ heightAt p .one 0 x ≠ 0
  derivative : ∀ D, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] p.T, ∀ e : Errors p .one,
    ∀ i : Fin 2, ∀ z ∈ segment 0 (D*par p t),
      |fields e i .z (t,z)| ≤ C*‖e‖*(p.T-t)^((p.m:ℝ)+p.β/2)
  smooth : ∀ (P : Coefficients (Fin 2)), ContDiffOn ℝ ∞ P.A p.strip → evenOn p P.A →
    P.A (p.T,0) = p.a → ContDiffOn ℝ ∞ P.B p.strip → oddOn p P.B →
    ∀ M, 0 ≤ M → (∀ i j, GlobalF p (P.C i j) M) → ∃ L, 0 ≤ L ∧ P.Local p .one L

theorem a5 (p : Params) : SingleEvent p := by
  refine ⟨heat_theory _ _,a5_weak p,seed_one p,real_root_count p.speed p.n,
    single_positive p,fun e _ => single_min p e,
    fun _ z _ => crossing_law Pattern.one.atCenter z,?_,
    correction_derivative p Pattern.one.atCenter,
    fun P a e t d o _ m g => P.smooth_single p a e t d o m g⟩
  intro x v
  exact ⟨(single_coefficients p x).1,(single_coefficients p x).2,
    (signed_formula Pattern.one.atCenter v).2.2⟩

theorem a5_crossing (p : Params) (e : Errors p .one) {x : ℝ} (h : H p.a (2*p.m) x = 0)
    (D : ℝ) :
    TendstoUniformlyOn (across 1 e 0 x)
      (fun s i => if i = 0 then (1/2:ℝ)^p.m * deriv (H p.a (2*p.m)) x * s
        else (1/2:ℝ)^p.m * H p.a (2*p.m+1) x)
      (𝓝[<] p.T) (Icc (-D) D) := by
  have y := crossing_limit Pattern.one.atCenter
    (show x ∈ rootsH p.a p.n from mem_rootsH.mpr h) zero_lt_one e D
  have q : signedPair p .one 0 x =
      fun s i => if i = 0 then (1/2:ℝ)^p.m * deriv (H p.a (2*p.m)) x * s
        else (1/2:ℝ)^p.m * H p.a (2*p.m+1) x := by
    funext s i
    rw [signedPair,(single_coefficients p x).1,(single_coefficients p x).2]
  rw [←q]
  exact y

end Ricci5.Kummer.Terminal
