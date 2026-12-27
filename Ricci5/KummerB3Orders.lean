import Ricci5.KummerB3Osc

/-! # Counting transverse derivatives with the central radius -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection
variable {Ω : Type*}

structure ScaleDomain (Ω : Type*) where
  z : Zone Ω
  w : Ω → Scales
  s : Ω → ℝ
  range : ∀ i, s i ∈ Icc (w i).a 1

namespace ScaleDomain
variable (p : ScaleDomain Ω)
theorem pos (i) : 0 < p.s i := (p.w i).spos (p.range i)
def H (i) := (p.w i).H (p.s i)
def R (i) := (p.w i).R (p.s i)
def W (i) := (p.w i).W (p.s i)
def M (i) := (p.w i).M (p.s i)
def N (i) := (p.w i).N (p.s i)
def Z (i) := (p.w i).Z (p.s i)
def rem (i) := (p.w i).remainder (p.s i)
def phase (i) := p.s i/(p.w i).L
def cost (i) := (p.w i).cost (p.s i)
def allTerms (i) := p.rem i + p.R i + p.W i*p.phase i + p.W i*(p.phase i)^2
theorem H_nn (i) : 0 ≤ p.H i := (p.w i).H_nn (p.range i)
theorem R_nn (i) : 0 ≤ p.R i := (p.w i).R_nn (p.s i)
theorem W_nn (i) : 0 ≤ p.W i := (p.w i).W_nn (p.range i)
theorem M_nn (i) : 0 ≤ p.M i := (p.w i).M_nn (p.range i)
theorem N_nn (i) : 0 ≤ p.N i := (p.w i).N_nn (p.s i)
theorem Z_nn (i) : 0 ≤ p.Z i := (p.w i).Z_nn (p.s i)
theorem rem_nn (i) : 0 ≤ p.rem i := (p.w i).remainder_nn (p.range i)
theorem phase_pos (i) : 0 < p.phase i := div_pos (p.pos i) (p.w i).Lpos
theorem cost_nn (i) : 0 ≤ p.cost i := (p.w i).cost_nn (p.range i)
theorem M_one (i) : p.M i ≤ 1 := (p.w i).M_one (p.range i)
theorem N_one (i) : p.N i ≤ 1 := (p.w i).N_one (p.range i)
theorem M_sq (i) : p.M i*p.M i ≤ p.N i := by rw [← sq]; exact (p.w i).M_sq (p.range i)
theorem R_H (i) : p.R i ≤ p.H i := le_add_of_nonneg_right (p.W_nn i)
theorem W_H (i) : p.W i ≤ p.H i := le_add_of_nonneg_left (p.R_nn i)
theorem M_phase (i) : p.M i ≤ p.phase i := mul_le_of_le_one_right (p.phase_pos i).le
  (pow_le_one₀ (div_pos (p.w i).pos (p.pos i)).le ((p.w i).ratio (p.range i)))
theorem N_phase (i) : p.N i ≤ (p.phase i)^2 := mul_le_of_le_one_right (sq_nonneg _)
  (pow_le_one₀ (div_pos (p.w i).pos (p.pos i)).le ((p.w i).ratio (p.range i)))

theorem HH (i) : p.H i * p.H i ≤ p.rem i := by
  rw [← sq]
  exact (le_add_of_nonneg_right (mul_nonneg (p.H_nn i) (p.M_nn i))).trans
    (le_add_of_nonneg_right (mul_nonneg (p.H_nn i) (p.N_nn i)))
theorem HM (i) : p.H i * p.M i ≤ p.rem i :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (p.H_nn i) (p.N_nn i)))
theorem HN (i) : p.H i * p.N i ≤ p.rem i :=
  le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (p.H_nn i) (p.M_nn i)))

theorem rem_all (i) : p.rem i ≤ p.allTerms i :=
  ((le_add_of_nonneg_right (p.R_nn i)).trans
    (le_add_of_nonneg_right (mul_nonneg (p.W_nn i) (p.phase_pos i).le))).trans
    (le_add_of_nonneg_right (mul_nonneg (p.W_nn i) (sq_nonneg _)))
theorem R_all (i) : p.R i ≤ p.allTerms i :=
  ((le_add_of_nonneg_left (p.rem_nn i)).trans
    (le_add_of_nonneg_right (mul_nonneg (p.W_nn i) (p.phase_pos i).le))).trans
    (le_add_of_nonneg_right (mul_nonneg (p.W_nn i) (sq_nonneg _)))
theorem W_first (i) : p.W i*p.phase i ≤ p.allTerms i :=
  (le_add_of_nonneg_left (add_nonneg (p.rem_nn i) (p.R_nn i))).trans
    (le_add_of_nonneg_right (mul_nonneg (p.W_nn i) (sq_nonneg _)))
theorem W_second (i) : p.W i*(p.phase i)^2 ≤ p.allTerms i :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg (p.rem_nn i) (p.R_nn i))
    (mul_nonneg (p.W_nn i) (p.phase_pos i).le))

end ScaleDomain

def Est (p : ScaleDomain Ω) (n : ℕ) (w f : Ω → ℝ) :=
  Big p.z (fun i => w i / p.s i^n) f

namespace Est
variable {p : ScaleDomain Ω} {n m : ℕ} {w v f g : Ω → ℝ}

theorem of_big (p : ScaleDomain Ω) (h : Big p.z w f) : Est p 0 w f := by
  simpa [Est] using h
theorem big (h : Est p 0 w f) : Big p.z w f := by simpa [Est] using h
theorem raw (h : Est p n w f) : Big p.z (fun i => w i/p.s i^n) f := h
theorem nonneg (h : Est p n w f) (i) : 0 ≤ w i :=
  by simpa using (le_div_iff₀ (pow_pos (p.pos i) n)).mp (h.raw.weight i)
theorem mono (h : Est p n w f) (a : ∀ i, w i ≤ v i) : Est p n v f :=
  h.raw.mono fun i => div_le_div_of_nonneg_right (a i) (pow_nonneg (p.pos i).le _)
theorem add (h : Est p n w f) (k : Est p n w g) : Est p n w (fun i => f i+g i) :=
  h.raw.add k.raw
theorem sub (h : Est p n w f) (k : Est p n w g) : Est p n w (fun i => f i-g i) :=
  h.raw.sub k.raw
theorem neg (h : Est p n w f) : Est p n w (fun i => -f i) := h.raw.neg
theorem congr (h : Est p n w f) (e : ∀ i, f i = g i) : Est p n w g := h.raw.congr e
theorem const_mul (h : Est p n w f) (a : ℝ) : Est p n w (fun i => a*f i) := h.raw.const_mul a
theorem mul_const (h : Est p n w f) (a : ℝ) : Est p n w (fun i => f i*a) := h.raw.mul_const a
theorem div_const (h : Est p n w f) (a : ℝ) : Est p n w (fun i => f i/a) := h.raw.div_const a

theorem mul (h : Est p n w f) (k : Est p m v g) :
    Est p (n+m) (fun i => w i*v i) (fun i => f i*g i) :=
  (h.raw.mul k.raw).mono (fun i => le_of_eq (by rw [pow_add,div_mul_div_comm]))

theorem mul_le (h : Est p n w f) {u : Ω → ℝ} (k : Est p m v g)
    (a : ∀ i, w i*v i ≤ u i) : Est p (n+m) u (fun i => f i*g i) :=
  (h.mul k).mono a

theorem left (h : Est p 0 1 f) (k : Est p n w g) : Est p n w (fun i => f i*g i) :=
  h.big.left k.raw
theorem right (h : Est p n w f) (k : Est p 0 1 g) : Est p n w (fun i => f i*g i) :=
  h.raw.right k.big
theorem raise (h : Est p n w f) (k : n ≤ m) : Est p m w f :=
  h.raw.mono (fun i => div_le_div_of_nonneg_left (h.nonneg _) (pow_pos (p.pos i) m)
    (pow_le_pow_of_le_one (p.pos i).le (p.range i).2 k))

theorem finite {ι : Type*} [Fintype ι] [Nonempty ι] {F : Ω → ι → ℝ}
    (h : ∀ j, Est p n w (fun i => F i j)) : Est p n w (fun i => ∑ j, F i j) :=
  Big.finite (fun j => (h j).raw)
theorem zero (hw : ∀ i, 0 ≤ w i) : Est p n w (fun _ => 0) :=
  Big.zero _ fun i => div_nonneg (hw _) (pow_nonneg (p.pos i).le n)
theorem const (p : ScaleDomain Ω) (a : ℝ) : Est p 0 1 (fun _ => a) :=
  of_big p (Big.const p.z a)

end Est
end Ricci5.Kummer.Projection
