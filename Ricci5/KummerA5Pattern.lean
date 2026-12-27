import Ricci5.KummerA5Join

/-! # The two interpolation problems and their prescribed real modes -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- A single unrestricted event, or a reflected pair with even solutions. -/
inductive Pattern where
  | one
  | pair (z : ℝ) (interior : z ∈ Ioo 0 Real.pi)

namespace Pattern

def center : Pattern → ℝ
  | one => 0
  | pair z _ => z

def atEvent (b : Pattern) (c : ℝ) : Prop := c = b.center ∨ c = -b.center

def Sym (b : Pattern) (p : Params) (f : Fn) := b ≠ one → evenOn p f

def freq : Pattern → ℕ → ℕ
  | one, d => (d+1)/2
  | pair _ _, d => d

def phase : Pattern → ℕ → ℝ
  | one, d => if d%2 = 0 then 0 else -(Real.pi/2)
  | pair _ _, _ => 0

def mode (b : Pattern) (i : ℕ) (x : ℝ) := Real.cos ((b.freq i:ℝ)*x + b.phase i)

def terminal : Pattern → ℕ → ℝ → ℝ
  | one, i, x => (1-Real.cos x)^(i/2) * (if i%2 = 0 then 1 else Real.sin x)
  | pair z _, i, x => (Real.cos x-Real.cos z)^i

/-- Coefficient of the first surviving spatial monomial at either signed event. -/
def lead : Pattern → ℝ → ℕ → ℝ
  | one, _, i => (1/2:ℝ)^(i/2)
  | pair _ _, c, i => (-Real.sin c)^i

theorem atCenter (b : Pattern) : b.atEvent b.center := .inl rfl
theorem atNegative (b : Pattern) : b.atEvent (-b.center) := .inr rfl

theorem atEvent.neg {b : Pattern} {c : ℝ} (a : b.atEvent c) : b.atEvent (-c) := by
  rcases a with rfl|rfl
  · exact atNegative _
  simp only [neg_neg]; exact atCenter _

theorem atEvent.one_zero {c : ℝ} (a : one.atEvent c) : c = 0 := by
  simpa [atEvent,center] using a

theorem atEvent.pair_cos {z c : ℝ} {hz : z ∈ Ioo 0 Real.pi}
    (a : (pair z hz).atEvent c) : Real.cos c = Real.cos z := by
  rcases a with rfl|rfl <;> simp [center]

theorem atEvent.nonzero {b : Pattern} {c : ℝ} (a : b.atEvent c) (i : ℕ) : b.lead c i ≠ 0 := by
  cases b with
  | one => unfold lead; positivity
  | pair z hz =>
    have s := (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
    rcases a with rfl|rfl <;> simp [lead,center,s]

theorem atEvent.positive {b : Pattern} {c : ℝ} (a : b.atEvent c) (m : ℕ) :
    0 < b.lead c (2*m) := by
  apply lt_of_le_of_ne _ (a.nonzero _).symm
  cases b with
  | one => unfold lead; positivity
  | pair z hz => rw [lead,pow_mul]; positivity

theorem mode_even (l : ℕ) : one.mode (2*l) = fun x => Real.cos ((l:ℝ)*x) := by
  ext; simp [mode,freq,phase,show (2*l+1)/2 = l by omega]
theorem mode_odd (l : ℕ) : one.mode (2*l+1) = fun x => Real.sin (((l:ℝ)+1)*x) := by
  ext; simp [mode,freq,phase,show (2*l+1+1)/2 = l+1 by omega,
    show (2*l+1)%2 = 1 by omega,←sub_eq_add_neg, Real.cos_sub_pi_div_two]
theorem mode_pair (z : ℝ) (hz : z ∈ Ioo 0 Real.pi) (l : ℕ) :
    (pair z hz).mode l = fun x => Real.cos ((l:ℝ)*x) := by
  ext; simp [mode,freq,phase]

theorem terminal_even (l : ℕ) : one.terminal (2*l) = fun x => (1-Real.cos x)^l := by
  ext; simp [terminal]
theorem terminal_odd (l : ℕ) : one.terminal (2*l+1) =
    fun x => (1-Real.cos x)^l * Real.sin x := by
  ext; simp [terminal,show (2*l+1)/2 = l by omega,show (2*l+1)%2 = 1 by omega]

end Pattern

abbrev Coeff (p : Params) := Fin (p.k+1) → ℝ

/-- Synthesizing the initial trace uses exactly k+1 real coefficients. -/
def synth (p : Params) (b : Pattern) : Coeff p →ₗ[ℝ] (ℝ → ℝ) where
  toFun y x := ∑ i : Fin (p.k+1), y i * b.mode i x
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc]

def modes (p : Params) (b : Pattern) := LinearMap.range (synth p b)

def Initial (p : Params) (b : Pattern) (U : Jet) :=
  (fun x => U .v (p.t₀,x)) ∈ modes p b

theorem mode_mem {p : Params} (b : Pattern) {i : ℕ} (h : i ≤ p.k) :
    b.mode i ∈ modes p b := by
  let j : Fin (p.k+1) := ⟨i,by omega⟩
  refine ⟨Pi.single j (1:ℝ),?_⟩
  ext x
  change ∑ l : Fin (p.k+1), (Pi.single j (1:ℝ) : Coeff p) l * b.mode l x = _
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,one_mul]
  · intro k _ hn; rw [Pi.single_eq_of_ne hn,zero_mul]
  simp

end Ricci5.Kummer.Terminal
