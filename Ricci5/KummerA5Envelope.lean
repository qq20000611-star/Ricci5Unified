import Ricci5.KummerA5Reach

/-! # Mass plus an envelope near one event, with no derivative of the source -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

structure Input₁ (p : Params) (c ε : ℝ) (f : Fn) (M : ℝ) : Prop where
  temp : Tempered (lifted p f)
  radius : 0 < ε
  nn : 0 ≤ M
  mass : total₁ (lifted p f) ≤ M
  bound : ∀ ⦃u⦄, u ∈ p.strip → u.1 < p.T → p.ρ c u ≤ spread p * ε →
    |f u| ≤ M * p.ρ c u ^ p.γ

variable {p : Params} {u : Point} {f : Fn} {c b r ε M A : ℝ} {y : Y}

theorem AllF.weak (a : AllF p c f A) (v : 0 ≤ A) (g : GlobalF p f M) (m : 0 ≤ M) :
    ∃ N, Input₁ p c p.base f N := by
  let L := total₁ (lifted p f)
  have n : 0 ≤ L := total₁_nn _
  refine ⟨A+L,of_bounded (g.lift m).data,p.base_pos,by positivity,le_add_of_nonneg_left v,?_⟩
  intro u h j _
  exact (a.growth (p.ρ_pos c j) _ (Box.of_mem _ h)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n) (Real.rpow_nonneg (p.ρ_nn _ _) _))

theorem Data₁.input (a : Data₁ p f) (d : 0 < ε) (m : 0 ≤ M)
    (h : ∀ u ∈ p.strip, u.1 < p.T → p.ρ c u ≤ ε → |f u| ≤ M * p.ρ c u ^ p.γ) :
    Input₁ p c (ε/spread p) f (M + liftCost p * mass₁ p f) := by
  have j := mul_nonneg (liftCost_nn p) (mass₁_nn p f)
  refine ⟨a.lift_bound.1,div_pos d (spread_pos p),add_nonneg m j,
    a.lift_bound.2.trans (le_add_of_nonneg_left m),?_⟩
  intro u x t l
  rw [mul_div_cancel₀ _ (spread_pos _).ne'] at l
  exact (h u x t l).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right j)
    (Real.rpow_nonneg (p.ρ_nn _ _) _))

theorem γ_size (p : Params) (y : Y) : size y ^ p.γ ≤ size y ^ p.k := by
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (size_one y) (by unfold Params.γ; linarith [p.w_lt])

def nearCost (p : Params) := spread p ^ p.γ / p.a
theorem nearCost_pos (p : Params) : 0 < nearCost p :=
  div_pos (Real.rpow_pos_of_pos (spread_pos _) _) p.speed

theorem Input₁.near (a : Input₁ p c ε f M) (g : Region p c ε b r u) (w : 0 < y.1)
    (l : b * size y ≤ ε) :
    |sample b (lifted p f) (up p u) y| ≤ nearCost p * M * r^p.γ * size y^p.k := by
  have m := a.nn
  have d := g.rad
  have n := nearCost_pos p
  have z := size_pos y
  by_cases e : up p u - δ b y ∈ slab p.length
  · have j : foot p b u y ∈ p.strip := down_mem e
    have s := a.bound j (foot_early g.box.mem g.pos w) (g.near j l)
    have i := Real.rpow_le_rpow (p.ρ_nn _ _) (g.growth j) p.γ_pos.le
    rw [Real.mul_rpow (mul_nonneg (spread_pos _).le d.le) z.le,
      Real.mul_rpow (spread_pos _).le d.le] at i
    rw [sample,lifted_eq _ e,abs_div,abs_of_pos p.speed]
    apply (div_le_div_of_nonneg_right (s.trans
      (mul_le_mul_of_nonneg_left i m)) p.speed.le).trans
    calc
      _ = nearCost p * M * r^p.γ * size y^p.γ := by unfold nearCost; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (γ_size _ _) (by positivity)
  rw [sample,lifted_off _ e,abs_zero]; positivity

def reach (p : Params) (c : ℝ) := 1 + (p.length + (|c| + p.base)) + p.base + p.base^2

theorem reach_pos (p : Params) (c : ℝ) : 0 < reach p c := by
  have := p.length_pos; have := p.base_pos; unfold reach; positivity

theorem Region.reach_le (a : Region p c ε b r u) : size (up p u)+b+b^2 ≤ reach p c := by
  have g := a.box.mem
  have t := p.elapsed g
  have h : |u.2| ≤ |c| + p.base := by
    have w := abs_add_le (u.2-c) c
    rw [sub_add_cancel] at w
    linarith [a.box.space,a.cap]
  have d := a.small.trans a.cap
  simp only [size,up,Prod.norm_def,Real.norm_eq_abs,norm_smul,norm_e,mul_one,
    abs_of_nonneg t.1,reach]
  have l := max_le (t.2.trans (le_add_of_nonneg_right (add_nonneg (abs_nonneg c) p.base_pos.le)))
    (h.trans (le_add_of_nonneg_left p.length_pos.le))
  linarith [pow_le_pow_left₀ a.pos.le d 2]

end Ricci5.Kummer.Terminal
