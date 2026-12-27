import Ricci5.KummerA5Recent

/-! # The pointwise estimate at the two lowest orders, before any Schauder hypothesis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c ε M r : ℝ} {f : Fn} {V : Chain} {j n : ℕ} {u : Point}

theorem point_order (p : Params) (c ε : ℝ) (l : j ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f V M⦄, Matched p c ε f V M →
      ∀ ⦃r⦄, 0 < r → r ≤ p.base → 2*r ≤ ε →
      Bdd (patch p c r) ((flow p f + V) j) (C * M * r^exponent p j) := by
  have q := show j ≤ p.k by have := p.k_ge; omega
  obtain ⟨A,d,h⟩ := coarse_small p c ε _ q
  let D := expense p c ε * geom (2-j)
  have g : 0 < D := mul_pos (expense_pos _ _ _) (geom_pos (small_order l))
  refine ⟨A+D * 2^exponent p j,by positivity,?_⟩
  intro f V M a r k b s u x
  obtain ⟨i,z,t⟩ := choose_level k b
  have e : level p i ≤ ε := t.le.trans s
  have v := x.inc z
  have m := h a k z t.le u x
  have j₁ := (a.input.recent_sum e l v).2
  have i₁ := Real.rpow_le_rpow (level_pos p i).le t.le (exponent_low q).le
  rw [Real.mul_rpow (by norm_num) k.le] at i₁
  have r₁ := j₁.trans (mul_le_mul_of_nonneg_left i₁ (mul_nonneg g.le a.input.nn))
  have u₁ : |recent p f i j u| ≤ D * 2^exponent p j * M * r^exponent p j :=
    r₁.trans_eq (by unfold D; ring)
  simp only [Pi.add_apply,a.input.cut e l v,add_right_comm (pastSum _ _ _ _ u)
    (recent _ _ _ _ u),add_mul]
  exact (abs_add_le _ _).trans (add_le_add m u₁)

/-- The derivative here is the derivative of the actual sum, even for
measurable unbounded forcing. -/
theorem Input₁.first (a : Input₁ p c ε f M) (d : 0 < r) (x : r ≤ p.base)
    (b : 2*r ≤ ε) (j : Box p c r u) (s : |u.2-c| < r) :
    HasDerivAt (fun z => flow p f 0 (u.1,z)) (flow p f 1 u) u.2 := by
  obtain ⟨i,h,l⟩ := choose_level d x
  exact a.space (l.le.trans b) (j.inc h) (s.trans_le h)

theorem Matched.first (a : Matched p c ε f V M) (d : 0 < r) (x : r ≤ p.base)
    (b : 2*r ≤ ε) (j : Box p c r u) (s : |u.2-c| < r) :
    HasDerivAt (fun z => (flow p f + V) 0 (u.1,z)) ((flow p f + V) 1 u) u.2 :=
  (a.input.first d x b j s).add (a.homogeneous.space 0 _ _)

end Ricci5.Kummer.Terminal
