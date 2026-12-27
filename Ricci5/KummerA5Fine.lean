import Ricci5.KummerA5FineTop

/-! # Full recent contribution up to order two at the cutoff scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c M : ℝ} {f : Fn} {n j : ℕ} {u : Point}

theorem Strong.fine_two (a : Strong p c f M) (n : ℕ) (z : Box p c (level p n) u) :
    |recent p f n 2 u| ≤ (sharpCost p * geom p.α * M) * level p n ^ p.γ := by
  have d := level_pos p n
  have e := a.fine_value z (by decide) le_rfl
  simp only [Nat.cast_ofNat,show 2+p.α-2 = p.α by ring] at e
  have j := geo_paid d p.holder.pos (a.amp_nn d)
    (fun k => e _ (scale_pos d k) (scale_le d k))
  apply j.2.trans_eq
  conv => rhs; rw [show (level p n)^p.γ = level p n^(p.γ-p.α) * level p n^p.α by
    rw [←Real.rpow_add d,sub_add_cancel]]
  unfold amp; ring

/-- A common bound for finitely many estimates. -/
theorem collect_cost {I : Type} [Finite I] (A : I → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, A i ≤ C := by
  obtain ⟨B,t⟩ := (Set.finite_range A).bddAbove
  exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),
    fun i => (t (mem_range_self _)).trans (le_max_right _ _)⟩

def finePrice (p : Params) (c : ℝ) (j : ℕ) :=
  if j ≤ 1 then expense p c p.base * geom (2-j) else sharpCost p * geom p.α

theorem fine_cost (p : Params) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f M}, Strong p c f M → Input₁ p c p.base f M → ∀ n,
      Partial (patch p c (level p n)) (recent p f n) p.α p.w (level p n) (C*M) := by
  obtain ⟨C,d,t⟩ := collect_cost (fun i : Fin 3 => finePrice p c i.val)
  let D := max C (max (oscFee p*sharpCost p) (tickFee p*sharpCost p))
  refine ⟨D,d.trans_le (le_max_left _ _),?_⟩
  intro f M a b n
  have v := level_pos p n
  have m := a.nn
  constructor
  · intro j l u z
    have q := (t ⟨j,by omega⟩).trans (show C ≤ D from le_max_left _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right q m) (by positivity))
    simp only [finePrice]
    split
    · rename_i h
      exact (b.recent_sum (level_le p n) h z).2
    · rename_i h
      have w : j = 2 := by omega
      subst j; rw [Nat.cast_ofNat]
      exact a.fine_two n z
  · refine (a.fine_hess n).mono ?_
    rw [amp,←mul_assoc,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ m
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (a.fine_tick n).mono ?_
    rw [amp,←mul_assoc,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ m
    exact (le_max_right _ _).trans (le_max_right _ _)

end Ricci5.Kummer.Terminal
