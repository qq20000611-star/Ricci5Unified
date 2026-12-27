import Ricci5.KummerA5Leading
import Ricci5.KummerA5System

/-! # Uniform parabolic coordinates and their physical derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

abbrev Errors (p : Params) (b : Pattern) := Solution p b (Fin 2)

def corePair {p : Params} {b : Pattern} (e : Errors p b) := seed p b 1 + fields e
def corrected {p : Params} {b : Pattern} (amp : ℝ) (e : Errors p b) :=
  seed p b amp + fields e

def zoom (p : Params) (c r s y : ℝ) : Point := (p.T - r^2*s,c+r*y)
def zoomFactor (p : Params) (i : Fin 2) (j : ℕ) (r : ℝ) := r^(p.d i-j)
def readScale (p : Params) (c : ℝ) (W : Vector (Fin 2)) (i : Fin 2)
    (j : ℕ) (r s y : ℝ) := chain (W i) j (zoom p c r s y) / zoomFactor p i j r

def view {p : Params} {b : Pattern} (e : Errors p b) (c : ℝ) (i : Fin 2) (j : ℕ) :=
  readScale p c (corePair e) i j

structure Chart (p : Params) (c D r s y : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  wide : 1 ≤ D
  centre : Centre p c (zoom p c r s y)
  fit : p.ρ c (zoom p c r s y) ≤ (D+1)*r

variable {p : Params} {b : Pattern} {c D r s y : ℝ}

theorem small_scale (p : Params) {D : ℝ} (d : 1 ≤ D) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 ∧ r^2 ≤ p.T-p.t₀ ∧ (D+1)*r < p.R := by
  have v := sub_pos.mpr p.span
  have u : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).pow 2)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, u.eventually (gt_mem_nhds v),
    Ioo_mem_nhdsGT (div_pos p.radius.1 (show 0 < D+1 by linarith))] with r a t w
  exact ⟨a.1,a.2.le,t.le,(mul_comm _ _).trans_lt ((lt_div_iff₀ (by linarith : 0 < D+1)).mp w.2)⟩

theorem charts (p : Params) (c : ℝ) (w : 1 ≤ D) :
    ∀ᶠ r in 𝓝[>] 0, ∀ s ∈ Ioc (0:ℝ) 1, ∀ y : ℝ, |y| ≤ D → Chart p c D r s y := by
  filter_upwards [small_scale p w] with r h s v y l
  obtain ⟨d,a,t,k⟩ := h
  have m : 0 < r^2*s := mul_pos (by positivity) v.1
  have u : r^2*s ≤ r^2 := mul_le_of_le_one_right (by positivity) v.2
  have x : zoom p c r s y ∈ p.strip := ⟨by change p.t₀ ≤ p.T-r^2*s; linarith,
    sub_le_self _ m.le⟩
  have z : p.ρ c (zoom p c r s y) ≤ (D+1)*r := by
    have : 0 ≤ D := by linarith
    apply (sq_le_sq₀ (p.ρ_nn _ _) (by positivity)).mp
    rw [Params.ρ_sq c x]
    simp only [zoom,add_sub_cancel_left,sub_sub_cancel,mul_pow]
    have v₁ := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs] at v₁
    nlinarith [mul_le_mul_of_nonneg_left v₁ (sq_nonneg r),
      mul_nonneg (show 0 ≤ D by linarith) (sq_nonneg r)]
  exact ⟨d,a,w,⟨x,p.ρ_pos _ (sub_lt_self _ m),z.trans_lt k⟩,z⟩

theorem polyJet_scale (n j : ℕ) (r s y : ℝ) :
    polyJet n j (r^2*s) (r*y) = r^(n-j)*polyJet n j s y := by
  induction j generalizing n with
  | zero => rw [poly_base,poly_base,Nat.sub_zero,heatPoly_parabolic_scaling]
  | succ j ih =>
    cases n with
    | zero => simp [polyJet]
    | succ n => rw [polyJet,polyJet,ih,Nat.succ_sub_succ_eq_sub]; ring

theorem zoom_monomial (p : Params) (c : ℝ) (i : Fin 2) (j : ℕ) (r s y : ℝ) :
    monomial p c (p.d i) j (zoom p c r s y) =
      zoomFactor p i j r * polyJet (p.d i) j (-p.a*s) y := by
  simp only [monomial,zoom,add_sub_cancel_left,show p.a*(p.T-r^2*s-p.T) = r^2*(-p.a*s) by ring,
    polyJet_scale,zoomFactor]

end Ricci5.Kummer.Terminal
