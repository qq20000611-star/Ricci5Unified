import Ricci5.KummerA2RoughSolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The circle strip, arbitrary positive diffusivity and the noninteger weight -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

abbrev Point := ℝ × ℝ
abbrev Fn := Point → ℝ

/-- Physical time comes first.  The spatial coordinate is a lift of the circle. -/
structure Params where
  t₀ : ℝ
  T : ℝ
  a : ℝ
  m : ℕ
  α : ℝ
  β : ℝ
  R : ℝ
  κ : ℝ
  span : t₀ < T
  speed : 0 < a
  order : 2 ≤ m
  holder : AxisHeat.Fraction α
  gain : AxisHeat.Fraction β
  radius : R ∈ Ioc (0:ℝ) 1
  aperture : κ ∈ Ioc (0:ℝ) 1

namespace Params
variable (p : Params)

def n := 2 * p.m
def k := p.n + 1
def w := (p.k : ℝ) + p.β
def γ := p.w - 2
def I := Icc p.t₀ p.T
def strip := {u : Point | u.1 ∈ p.I}
def ρ (c : ℝ) (u : Point) := Real.sqrt ((u.2-c)^2 + (p.T-u.1))

theorem n_ge : 4 ≤ p.n := by unfold n; have := p.order; omega
theorem k_ge : 5 ≤ p.k := Nat.succ_le_succ p.n_ge
theorem k_lt : (p.k:ℝ) < p.w := lt_add_of_pos_right _ p.gain.pos
theorem w_lt : p.w < (p.k:ℝ)+1 := add_lt_add_right p.gain.lt _
theorem n_lt : (p.n:ℝ) < p.w := by
  have : (p.n:ℝ) < p.k := by exact_mod_cast Nat.lt_succ_self p.n
  exact this.trans p.k_lt
theorem γ_lt : p.γ < (p.n:ℝ) := by
  have h := p.w_lt
  rw [k,Nat.cast_succ] at h
  unfold γ
  linarith
theorem large : 5 < p.w := lt_of_le_of_lt (by exact_mod_cast p.k_ge) p.k_lt
theorem γ_pos : 0 < p.γ := by unfold γ; linarith [p.large]
theorem γ_gap : 0 < p.γ - p.α := by unfold γ; linarith [p.holder.lt,p.large]
theorem first : p.t₀ ∈ p.I := ⟨le_rfl,p.span.le⟩
theorem last : p.T ∈ p.I := ⟨p.span.le,le_rfl⟩
theorem closed : IsClosed p.strip := isClosed_Icc.preimage continuous_fst
theorem meas : MeasurableSet p.strip := p.closed.measurableSet

variable {p} {u : Point}
theorem ρ_sq (c : ℝ) (h : u ∈ p.strip) : p.ρ c u ^ 2 = (u.2-c)^2 + (p.T-u.1) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sub_nonneg.mpr h.2))
theorem ρ_nn (p : Params) (c : ℝ) (u : Point) : 0 ≤ p.ρ c u := Real.sqrt_nonneg _
theorem ρ_pos (p : Params) (c : ℝ) (h : u.1 < p.T) : 0 < p.ρ c u :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr h))
theorem dx (c : ℝ) (h : u ∈ p.strip) : |u.2-c| ≤ p.ρ c u := by
  apply (sq_le_sq₀ (abs_nonneg _) (p.ρ_nn c u)).mp
  rw [sq_abs,ρ_sq c h]; linarith [h.2]
theorem dt (c : ℝ) (h : u ∈ p.strip) : p.T-u.1 ≤ p.ρ c u ^ 2 := by
  rw [ρ_sq c h]; exact le_add_of_nonneg_left (sq_nonneg _)
end Params

/-- Spatial and temporal size at parabolic separation h. -/
structure Close (u v : Point) (h : ℝ) : Prop where
  space : |v.2-u.2| ≤ h
  time : |v.1-u.1| ≤ h^2

def distP (u v : Point) := |v.2-u.2| + Real.sqrt |v.1-u.1|

variable {p : Params} {u v y : Point} {h r c : ℝ}

theorem Close.refl (u : Point) (h : 0 ≤ r) : Close u u r := ⟨by simpa,by simp [sq_nonneg]⟩
theorem Close.symm (e : Close u v h) : Close v u h :=
  ⟨(abs_sub_comm _ _).trans_le e.space,(abs_sub_comm _ _).trans_le e.time⟩
theorem Close.nn (e : Close u v h) : 0 ≤ h := (abs_nonneg _).trans e.space
theorem Close.inc (e : Close u v h) (g : h ≤ r) : Close u v r :=
  ⟨e.space.trans g,e.time.trans (pow_le_pow_left₀ e.nn g _)⟩
theorem Close.join (e : Close u v h) (g : Close v y r) : Close u y (h+r) :=
  ⟨(abs_sub_le _ v.2 _).trans ((add_le_add g.space e.space).trans_eq (add_comm _ _)),
   (abs_sub_le _ v.1 _).trans ((add_le_add g.time e.time).trans
      (by nlinarith [mul_nonneg e.nn g.nn]))⟩
theorem Close.dist (e : Close u v h) : distP u v ≤ 2*h := by
  unfold distP; linarith [e.space,Real.sqrt_le_iff.mpr ⟨e.nn,e.time⟩]
theorem close_dist (u v : Point) : Close u v (distP u v) := by
  refine ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _),?_⟩
  exact (Real.sqrt_le_iff.mp (le_add_of_nonneg_left (abs_nonneg _) :
    Real.sqrt |v.1-u.1| ≤ distP u v)).2

def circle (F : Fn) := ∀ t, Function.Periodic (fun x => F (t,x)) (2*Real.pi)
def reflected (F : Fn) := ∀ t x, F (t,-x) = F (t,x)
def flip (u : Point) : Point := (u.1,-u.2)
@[simp] theorem flip_flip (u) : flip (flip u) = u := by simp [flip]
@[simp] theorem flip_close : Close (flip u) (flip v) h ↔ Close u v h := by
  constructor <;> rintro ⟨a,b⟩ <;> refine ⟨?_,b⟩ <;>
    simp only [flip,sub_neg_eq_add,neg_add_eq_sub,abs_sub_comm u.2 v.2] at a ⊢ <;> exact a

end Ricci5.Kummer.Terminal
