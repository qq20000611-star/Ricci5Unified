import Ricci5.KummerA4Pull

/-! # Global Hölder algebra for transformed coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

def Holder (p : Params) (f : Fn) := ∃ M, 0 ≤ M ∧ GlobalF p f M

namespace Holder

variable {f g : Fn}

theorem short (i : 0 ≤ M) (j : 0 ≤ K) (a : Bdd p.strip f M)
    (w : ∀ ⦃u⦄, u ∈ p.strip → ∀ ⦃v⦄, v ∈ p.strip →
      ∀ ⦃h : ℝ⦄, 0 < h → h ≤ 1 → Close u v h → |f v-f u| ≤ K*h^p.α) : Holder p f := by
  refine ⟨2*(M+K),by positivity,?_,?_⟩
  · simp only [Real.one_rpow,mul_one]; exact a.mono (by linarith)
  apply osc_from_short zero_lt_one (add_nonneg i j) p.holder.pos.le
  · simp only [Real.one_rpow,mul_one]; exact a.mono (by linarith)
  intro u l v m h d e k
  simp only [Real.one_rpow,mul_one]
  exact (w l m d e k).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem from_lip (i : 0 ≤ M) (j : 0 ≤ K) (a : Bdd p.strip f M)
    (w : ∀ ⦃u⦄, u ∈ p.strip → ∀ ⦃v⦄, v ∈ p.strip →
      ∀ ⦃h : ℝ⦄, 0 < h → h ≤ 1 → Close u v h → |f v-f u| ≤ K*h) : Holder p f := by
  apply short i j a
  intro u s v t h d e k
  have y := Real.rpow_le_rpow_of_exponent_ge d e p.holder.lt.le
  rw [Real.rpow_one] at y
  exact (w s t d e k).trans (mul_le_mul_of_nonneg_left y j)

theorem const (p : Params) (x : ℝ) : Holder p (fun _ => x) :=
  from_lip (abs_nonneg x) le_rfl (fun _ _ => le_rfl) (by intros; simp)

theorem add (a : Holder p f) (b : Holder p g) : Holder p (f+g) := by
  obtain ⟨x,i,s⟩ := a
  obtain ⟨y,j,t⟩ := b
  exact ⟨_,add_nonneg i j,Source.add s t⟩

theorem sub (a : Holder p f) (b : Holder p g) : Holder p (f-g) := by
  obtain ⟨x,i,s⟩ := a
  obtain ⟨y,j,t⟩ := b
  exact ⟨_,add_nonneg i j,Source.sub s t⟩

theorem mul (a : Holder p f) (b : Holder p g) : Holder p (f*g) := by
  obtain ⟨x,i,s⟩ := a
  obtain ⟨y,j,t⟩ := b
  exact ⟨2*x*y,by positivity,(Source.mul s t zero_lt_one i j).unit 0⟩

theorem inv (a : Holder p f) (j : ∀ u ∈ p.strip, 1/2 ≤ f u) : Holder p f⁻¹ := by
  obtain ⟨N,i,s⟩ := a
  have k (u) (h : u ∈ p.strip) : 0 < f u := by linarith [j u h]
  have l (u) (h : u ∈ p.strip) : |(f u)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (k _ h)),inv_le_iff_one_le_mul₀ (k _ h)]
    linarith [j u h]
  apply short (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 8*N) l
  intro u h v g r d _ c
  rw [show (f v)⁻¹-(f u)⁻¹ = (f v)⁻¹*(f u)⁻¹*(f u-f v) by
    have := k u h; have := k v g; field_simp,abs_mul,abs_mul,abs_sub_comm]
  rw [show 8*N*r^p.α = 4*(2*N*r^p.α) by ring]
  exact mul_le_mul ((mul_le_mul (l v g) (l u h) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)) (s.osc.near p.holder i h g d c) (abs_nonneg _) (by norm_num)

end Holder

end Anchor

end Ricci5.Kummer.Terminal
