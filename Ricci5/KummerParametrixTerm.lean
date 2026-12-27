import Ricci5.KummerParametrixTrace
import Ricci5.KummerParametrixStability

/-! # Separate smallness of second-order coefficient oscillations and lower-order couplings -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

def size (δ α : ℝ) (w : Word) := if degree w = 2 then δ^α else δ
def seminorm (δ α : ℝ) (w : Word) := if degree w = 2 then (1:ℝ) else 6*δ^(1-α)

theorem Window.bounds (h : Window T α δ) (p : Par T V 2 α M) (g : Initial V)
    (n : 0 ≤ M) (l : degree w ≤ 2) (k : w ≠ dt) :
    Bdd (slab T) (V w) (M*size δ α w) ∧ Osc (slab T) (V w) α (M*seminorm δ α w) := by
  rcases l.eq_or_lt with e|e
  · simp only [size,seminorm,e,ite_true,mul_one]
    exact ⟨h.top p g e k,p.estimates.top _ e⟩
  simp only [size,seminorm,e.ne,ite_false]
  exact ⟨h.low n p g (by omega),(h.lower_osc n p g (by omega)).mono (by linarith only [show 6*M*δ^(1-α) = M*(6*δ^(1-α)) by ring])⟩

/-- One scalar entry. An index can pair a chart and a tensor component. -/
structure Term (I : Type*) (T α : ℝ) where
  input : I
  word : Word
  order : degree word ≤ 2
  spatial : word ≠ dt
  coeff : Field
  change : Y → Y
  m : ℝ
  d : ℝ
  L : ℝ
  bound : Bdd (slab T) coeff m
  osc : Osc (slab T) coeff α d
  trans : Transport T L coeff change
  size_nn : 0 ≤ m
  osc_nn : 0 ≤ d

namespace Term

def apply (a : Term I T α) (U : I → Tower) (z : Y) :=
  a.coeff z * U a.input a.word (a.change z)

def price (a : Term I T α) (δ : ℝ) :=
  a.m * seminorm δ α a.word * a.L^α + (a.m+a.d) * size δ α a.word

variable (a : Term I T α)

theorem price_nn (h : Window T α δ) : 0 ≤ a.price δ := by
  have := h.pos
  have := a.trans.pos
  have := a.size_nn
  have := a.osc_nn
  unfold price size seminorm
  split <;> positivity

theorem sub (U V : I → Tower) : a.apply (U-V) = a.apply U - a.apply V := by
  funext z
  simp [apply,mul_sub]

theorem estimate (h : Window T α δ) (p : Control T α M P₁) :
    Bdd (slab T) (a.apply P₁) (a.price δ*M) ∧
      Osc (slab T) (a.apply P₁) α (a.price δ*M) := by
  obtain ⟨g,k⟩ := h.bounds (p.par a.input) (p.start a.input) p.nn a.order a.spatial
  have j := h.pos
  have n := p.nn
  have l := a.trans.pos
  have i := a.size_nn
  have q := a.osc_nn
  have v : 0 ≤ size δ α a.word := by unfold size; split <;> positivity
  have w : 0 ≤ seminorm δ α a.word := by unfold seminorm; split <;> positivity
  constructor
  · apply (a.trans.sup a.bound g i (mul_nonneg n v)).mono
    unfold price
    linarith only [show 0 ≤ a.m * seminorm δ α a.word * a.L^α * M by positivity,
      show 0 ≤ a.d * size δ α a.word * M by positivity]
  apply (a.trans.osc a.bound a.osc g k i (mul_nonneg n w)).mono
  unfold price
  linarith only [show 0 ≤ a.m * size δ α a.word * M by positivity]

end Term

end Ricci5.Parametrix
