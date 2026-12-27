import Ricci5.KummerA3Theorem

/-! # Quantified A3 statement with the original moments, the two bounds and uniqueness -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open MeasureTheory
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K α : ℝ}
variable {ι H U E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ∀ n, Material (p n) ι H}

/-- The constants work simultaneously for every source. The multiplier
    bound holds for any admissible pair, before choosing a solution map. -/
theorem a3 [∀ n, Nonempty (A n)] [∀ n, CompleteSpace (X n)] [∀ n, CompleteSpace (Z n)]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K)
    (q : ∀ n, Physical s m U E α K n)
    (u : Cylinders a p K) (geometry : u.Geometry) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀, ∀ f : Y n,
      (∃! r : X n × Z n, (p n).P r.1 = f + (p n).M r.2 ∧ (m n).constraint r.1) ∧
      ∀ w v, (p n).P w = f + (p n).M v → (m n).constraint w →
        ‖w‖ + ‖v‖ ≤ C * ‖f‖ ∧
        ‖v‖ ≤ C * ‖f‖ + C * ((⨆ x, s.a n x / s.L n x +
          (s.a n x / s.I n x)^(s.σ+2)) + s.geo n) * ‖w‖ := by
  obtain ⟨lim,B,hB,n₀,H⟩ := moving_cap_heat_inverse hal hk q u geometry
  let D := constant K s.σ
  refine ⟨lim,max B D,hB.trans_le (le_max_left _ _),n₀,?_⟩
  intro n hn f
  obtain ⟨W,R,h⟩ := H n hn
  obtain ⟨sol,uniq,bd,mu,_⟩ := h f
  constructor
  · refine ⟨(W f,R f),sol,?_⟩
    rintro ⟨w,v⟩ hv
    obtain ⟨rfl,rfl⟩ := uniq w v hv
    rfl
  intro w v eq free
  obtain ⟨rfl,rfl⟩ := uniq w v ⟨eq,free⟩
  exact ⟨bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    mu.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right B D) (s.nn n)) (norm_nonneg _)))⟩
end Ricci5.Kummer.MovingCap
