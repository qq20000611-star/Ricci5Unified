import Ricci5.KummerA5Mixed

/-! # Unpunctured pointwise estimates through the final time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {c η M ε : ℝ} {u : Point} {j : ℕ} {f : Fn} {V : Chain}

theorem at_zero_weight {q : ℝ} (e : 0 < q) (m : 0 < η) {x : ℝ}
    (a : ∀ r, 0 < r → r ≤ η → |x| ≤ M*r^q) : x = 0 := by
  have h : Tendsto (fun r : ℝ => M * r^q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow e.ne',mul_zero] using
      ((Real.continuous_rpow_const e.le).continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)).tendsto.const_mul M
  apply abs_eq_zero.mp
  refine le_antisymm (ge_of_tendsto h ?_) (abs_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT m] with r b
  exact a r b.1 b.2.le

theorem TwoOrders.radial (d : 0 < η) (s : ∀ {r}, 0 < r → r ≤ η → TwoOrders p c r V M)
    (m : u ∈ p.strip) (l : p.ρ c u < η) (q : j ≤ 1) :
    |V j u| ≤ M*p.ρ c u^(p.w-(j:ℝ)) := by
  have e : 0 < p.w - (j:ℝ) := exponent_low (show j ≤ p.k by have := p.k_ge; omega)
  rcases (p.ρ_nn c u).eq_or_lt with r|r
  · have z := at_zero_weight (x:=V j u) (M:=M) e d
      (fun _ t g => (s t g).value j q u ((Box.of_mem c m).inc (r.symm.le.trans t.le)))
    rw [z,←r,abs_zero,Real.zero_rpow e.ne',mul_zero]
  exact (s r l.le).value j q u (Box.of_mem _ m)

theorem WeightedL1.moment (a : WeightedL1 p c ε f M) (d : 0 < ε)
    (i : Fin (p.k+1)) :
    IntegrableOn (periodSource p f (event p c) i) (turn (Ico p.t₀ p.T)) ∧
      moments p c f i = ∫ s in Ico p.t₀ p.T, ∫ x in Ico (-Real.pi) Real.pi,
        iteratedDeriv i (periodicKernel p (p.T-s)) (c-x) * f (s,x) := by
  have w := (a.input' d).terminal_absolute (show i.val ≤ p.k by omega)
  exact ⟨(w.period_integral a.circ).1,w.iterated a.circ⟩

theorem WeightedL1.absolute (a : WeightedL1 p c ε f M) (d : 0 < ε)
    (m : u ∈ p.strip) (g : p.ρ c u < min p.base (ε/spread p/2)) (q : j ≤ 1) :
    AbsoluteJet p f u j := by
  have h := a.input' d
  have e : 0 < min p.base (ε/spread p/2) :=
    lt_min p.base_pos (half_pos (div_pos d (spread_pos p)))
  obtain ⟨i,l,w⟩ := choose_level e (min_le_left _ _)
  exact h.local_absolute (w.le.trans (by linarith [min_le_right p.base (ε/spread p/2)]))
    ((Box.of_mem c m).inc (g.le.trans l)) q

end Ricci5.Kummer.Terminal
