import Ricci5.KummerA4Restriction

/-! # Choosing the late strip uniformly for orientation, localization and unit principal speed -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

/-- The original coefficient is one in two spacetime neighborhoods. -/
def Flat (p : Params) (A : Fn) (z : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ c, c = z ∨ c = -z → ∀ u ∈ patch p c r, A u = 1

structure Aligned (p : Params) (A B G : Fn) (M r : ℝ) (φ : Motion) : Prop where
  drift : Drift p B G M
  cut : Cutoff φ.z r φ.χ
  path : Path p B φ.z φ.b
  jac : ∀ u ∈ p.strip, |φ.D u - 1| ≤ 1/2
  right : ∀ x, |x-φ.z| ≤ 2*p.R → φ.χ =ᶠ[𝓝 x] fun _ => 1
  left : ∀ x, |x-(-φ.z)| ≤ 2*p.R → φ.χ =ᶠ[𝓝 x] fun _ => -1
  flat : ∀ c, c = φ.z ∨ c = -φ.z → ∀ u ∈ p.strip, |u.2-c| ≤ 2*p.R → A (φ.map u) = 1

theorem Motion.align {φ : Motion} (d : Drift p B G M) (l : Cutoff φ.z r φ.χ)
    (a : Path p B φ.z φ.b) (f : Flat p A φ.z) (w : 0 < K) :
    ∃ q, Short p q ∧ q.R < K ∧ q.T-q.t₀ < K ∧ Aligned q A B G M r φ := by
  obtain ⟨N,i,g⟩ := per_bound (per_deriv l.periodic) (l.smooth.continuous_deriv (by simp))
  obtain ⟨R,j,u,v⟩ := l.localization
  obtain ⟨S,k,y⟩ := f
  have n := d.nn
  obtain ⟨q,e,h,t⟩ := shorten p (show 0 <
      min (min K (R/4)) (min (S^2) (min (S/(M+2)) (1/(2*N*M+1)))) by positivity)
  simp only [lt_min_iff] at h t
  have o : 2*q.R < R := by linarith [h.1.2]
  have b (t) (i : t ∈ q.I) := (a.displacement d (e.times i)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub e.last.ge i.1) d.nn)
  refine ⟨q,e,h.1.1,t.1.1,e.drift d,l,e.path a,?_,
    fun _ m => u _ (m.trans_lt o),fun _ m => v _ (m.trans_lt o),?_⟩
  · intro x hx
    simp only [Motion.D,add_sub_cancel_left,abs_mul]
    apply (mul_le_mul (g _) (b _ hx) (abs_nonneg _) i.le).trans
    have m := (lt_div_iff₀ (by positivity : 0 < 2*N*M+1)).mp t.2.2.2
    linarith [q.span]
  intro c hc x hx h₀
  have s : |φ.χ x.2| = 1 := by
    rcases hc with rfl|rfl
    · rw [(u _ (h₀.trans_lt o)).eq_of_nhds,abs_one]
    rw [(v _ (h₀.trans_lt o)).eq_of_nhds,abs_neg,abs_one]
  have m : |φ.pos x-x.2| ≤ M*(q.T-q.t₀) := by
    rw [Motion.pos,add_sub_cancel_left,abs_mul,s,one_mul]; exact b _ hx
  apply y c hc
  refine ⟨e.strip hx,?_,?_⟩
  · apply (abs_sub_le (φ.pos x) x.2 c).trans
    have y₁ := (lt_div_iff₀ (by positivity : 0 < M+2)).mp h.2.2.1
    have y₂ := (lt_div_iff₀ (by positivity : 0 < M+2)).mp t.2.2.1
    rcases le_total q.R (q.T-q.t₀) with i|i
    · linarith
    nlinarith [mul_le_mul_of_nonneg_left i n]
  exact (sub_le_sub e.last.ge hx.1).trans t.2.1.le

end Anchor

end Ricci5.Kummer.Terminal
