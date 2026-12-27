import Ricci5.KummerA5Operations

/-! # From punctured cylinders to growth including the terminal point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {c α q M L r : ℝ} {f : Fn} {u : Point}

/-- No value at the centre is imposed in addition to the punctured-cylinder norm. -/
theorem at_tip (a : Osc p.strip f α M) (d : 0 < α) (e : 0 < q)
    (l : ∀ ⦃y⦄, Centre p c y → |f y| ≤ L * p.ρ c y ^ q) :
    f (p.T,c) = 0 := by
  have limit (x : ℝ) (b : 0 < x) (K : ℝ) :
      Tendsto (fun h : ℝ => K * h^x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow b.ne',mul_zero] using
      ((Real.continuous_rpow_const b.le).continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)).tendsto.const_mul K
  have lim := (limit α d M).add (limit q e L)
  rw [zero_add] at lim
  apply abs_eq_zero.mp
  refine le_antisymm (ge_of_tendsto lim ?_) (abs_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT p.radius.1] with h b
  let y : Point := (p.T,c+h)
  have eq : p.ρ c y = h := by
    simp [Params.ρ,y,Real.sqrt_sq b.1.le]
  have m : Centre p c y := ⟨p.last,eq.symm ▸ b.1,by rw [eq]; exact b.2⟩
  have t : distP y (p.T,c) ≤ h := by simp [distP,y,abs_of_pos b.1]
  have s := l m
  rw [eq] at s
  convert (abs_add_le (f (p.T,c)-f y) (f y)).trans (add_le_add
    (a m.mem (show (p.T,c) ∈ p.strip from p.last) b.1 t) s) using 1
  rw [sub_add_cancel]

theorem LocalF.growth (a : LocalF p c f p.γ L) (g : GlobalF p f M)
    (m : 0 ≤ M) (j : 0 ≤ L) (e : u ∈ p.strip) :
    |f u| ≤ (L + M/p.R^p.γ) * p.ρ c u ^ p.γ := by
  have t (u) (b : Centre p c u) : |f u| ≤ L * p.ρ c u ^ p.γ := (a b).sup _ b.self
  have d := p.radius.1
  have s := p.ρ_nn c u
  rcases s.eq_or_lt with x|x
  · have eq := Params.ρ_sq c e
    rw [←x] at eq
    have eu : u = (p.T,c) := Prod.ext
      (by nlinarith [sq_nonneg (u.2-c),e.2]) (by nlinarith [e.2])
    rw [eu,at_tip (c:=c) g.osc p.holder.pos p.γ_pos (fun v b => t v b),abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (p.ρ_nn _ _) _)
  by_cases y : p.ρ c u < p.R
  · exact (t u ⟨e,x,y⟩).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  apply (g.sup u e).trans
  calc
    _ = M / p.R^p.γ * p.R^p.γ := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left j)
      (Real.rpow_le_rpow d.le (le_of_not_gt y) p.γ_pos.le) (by positivity) (by positivity)

/-- Constants in a power-weighted estimate can be chosen on every concentric box. -/
def Grows (p : Params) (c : ℝ) (f : Fn) (q A : ℝ) :=
  ∀ ⦃r⦄, 0 < r → Bdd (patch p c r) f (A * r^q)

theorem growth_box {A : ℝ} (a : 0 ≤ A) (d : 0 ≤ q)
    (b : ∀ u ∈ p.strip, |f u| ≤ A * p.ρ c u ^ q) : Grows p c f q (A * 2^q) := by
  intro r s y j
  rw [mul_assoc,←Real.mul_rpow (by norm_num) s.le]
  exact (b y j.mem).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (p.ρ_nn _ _) j.rad d) a)

end Ricci5.Kummer.Terminal
