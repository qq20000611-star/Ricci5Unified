import Ricci5.KummerMixedRaiseStep
import Ricci5.KummerIteratedTail
import Ricci5.KummerShiftRecursion
import Ricci5.KummerOnBallSum
import Ricci5.KummerChartGaugeBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mixed differentiation of an operator along a scalar parameter
acting on a varying field. Each step either differentiates the field
or passes a scalar chain factor to the field before raising. This
allows the full second-order spatial bound to be reused at every step. -/
noncomputable section
open Metric Topology Filter Set
open scoped ContDiff
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

def mixedRaiseCost (D M : ℕ → ℝ) (K : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, k, C => M k * (K*C 0)
  | n+1, k, C =>
    mixedRaiseCost D M K n (k+1) (frechetSmulCost (fun j => D (j+1)) C) +
      mixedRaiseCost D M K n k (fun j => C (j+1))

set_option maxHeartbeats 3100000 in
theorem mixed_raise_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E → ℝ → E →L[ℝ] E} {φ : (Tip → ℝ) → ℝ} {u : Tip → ℝ}
    {o : E} {s δ α K a z : ℝ} {D M : ℕ → ℝ} {R : W → E → E}
    (hs : s < δ) (ha : 0 ≤ a)
    (eval : ∀ x ∈ ball o δ, ∃ L : W →L[ℝ] E, ∀ w, R w x = L w)
    (read : ∀ {B : ℝ} (w : W), ‖w‖ ≤ B * a → OnBall (R w) o s α (K*B*z))
    (reg : ∀ x ∈ ball o δ, ∀ᶠ v in 𝓝 u, ContDiffAt ℝ (⊤ : ℕ∞) (A x) (φ v))
    (act : ∀ k, ∀ {w : E → E} {B : ℝ}, OnBall w o s α B →
      OnBall (fun x => (iteratedDeriv k (A x) (φ u)) (w x)) o s α (M k * B))
    (dφ : ContDiffAt ℝ (⊤ : ℕ∞) φ u) (bφ : ∀ n, ‖iteratedFDeriv ℝ n φ u‖ ≤ D n)
    (n k : ℕ) {C : ℕ → ℝ} {w : (Tip → ℝ) → W}
    (dw : ContDiffAt ℝ (⊤ : ℕ∞) w u) (bw : ∀ n, ‖iteratedFDeriv ℝ n w u‖ ≤ C n * a)
    (d : Fin n → (Tip → ℝ)) (unit : ∀ j, ‖d j‖ ≤ 1) :
    OnBall (fun x => iteratedFDeriv ℝ n
      (fun v => iteratedDeriv k (A x) (φ v) (R (w v) x)) u d)
      o s α (mixedRaiseCost D M K n k C * z) := by
  induction n generalizing k w C with
  | zero =>
    have b := bw 0
    rw [norm_iteratedFDeriv_zero] at b
    rw [mixedRaiseCost,mul_assoc (M k)]
    exact act k (read _ b)
  | succ n ih =>
    let h := d (Fin.last n)
    let w₁ := fun v => fderiv ℝ φ v h • w v
    let w₂ := fun v => fderiv ℝ w v h
    obtain ⟨d₁,d₂,bd⟩ := raise_input_jets (h:=h) ha (unit _) dφ dw bφ bw
    have ui (j) : ‖Fin.init d j‖ ≤ 1 := unit j.castSucc
    have q₁ := ih (k+1) (w:=w₁) (C:=frechetSmulCost (fun j => D (j+1)) C)
      d₁ (fun j => (bd j).1) (Fin.init d) ui
    have q₂ := ih k (w:=w₂) (C:=fun j => C (j+1)) d₂ (fun j => (bd j).2) (Fin.init d) ui
    rw [mixedRaiseCost,add_mul]
    apply (q₁.add q₂).of_germs
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hs hx)] with y hy
    obtain ⟨L,eq⟩ := eval y hy
    have near := reg y hy
    have sm := near.self_of_nhds
    simp only [Pi.add_apply,eq]
    apply iterated_tail_sum d (mixed_raise_smooth L sm dφ dw k)
      (mixed_raise_smooth L sm dφ d₁ (k+1)) (mixed_raise_smooth L sm dφ d₂ k)
    have hp1 : ContDiffAt ℝ 1 φ u := dφ.of_le (by simp)
    have hw1 : ContDiffAt ℝ 1 w u := dw.of_le (by simp)
    filter_upwards [near,hp1.eventually (by simp),
      hw1.eventually (by simp)] with v hv pv wv
    exact mixed_raise_step L hv (pv.differentiableAt (by simp)) (wv.differentiableAt (by simp)) k h

end Ricci5.Kummer.RealGeometry
