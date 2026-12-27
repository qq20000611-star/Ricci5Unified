import Ricci5.KummerA5Regular

/-! # Hölder products, finite rows and exact shifts of the scaling weight -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {D : Set Point} {f g : Fn} {U : Jet} {p : Params} {q b r M N α : ℝ}

theorem Source.mul (a : Source D f α q r M) (z : Source D g α b r N)
    (d : 0 < r) (m : 0 ≤ M) (n : 0 ≤ N) :
    Source D (f*g) α (q+b) r (2*M*N) := by
  constructor
  · intro u h
    rw [Pi.mul_apply,abs_mul,Real.rpow_add d]
    apply (mul_le_mul (a.sup u h) (z.sup u h) (abs_nonneg _) (by positivity)).trans
    nlinarith [show 0 ≤ M*N*(r^q*r^b) by positivity]
  intro x h y k t i e
  have u := mul_le_mul (a.osc h k i e) (z.sup y k) (abs_nonneg _) (by positivity)
  have v := mul_le_mul (a.sup x h) (z.osc h k i e) (abs_nonneg _) (by positivity)
  have f₁ : r^(q+b-α) = r^(q-α)*r^b := by rw [←Real.rpow_add d]; ring_nf
  have f₂ : r^q * r^(b-α) = r^(q+b-α) := by rw [←Real.rpow_add d]; ring_nf
  rw [Pi.mul_apply,Pi.mul_apply,show f y*g y - f x*g x =
    (f y-f x)*g y + f x*(g y-g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add u v).trans_eq
  calc
    _ = M*N*r^(q+b-α)*t^α + M*N*r^(q+b-α)*t^α := by
      congr 1
      · rw [f₁]; ring
      rw [←f₂]; ring
    _ = _ := by ring

theorem Source.change_weight (a : Source D f α q r M) (d : 0 < r) (b : ℝ) :
    Source D f α b r (M * r^(q-b)) := by
  constructor
  · rw [mul_assoc,←Real.rpow_add d,sub_add_cancel]; exact a.sup
  rw [mul_assoc,←Real.rpow_add d,sub_add_sub_cancel]; exact a.osc

theorem Source.lower (a : Source D f α q r M) (d : 0 < r) (l : r ≤ 1)
    (n : 0 ≤ M) (h : b ≤ q) : Source D f α b r M := by
  refine (a.change_weight d b).mono d (mul_le_of_le_one_right n ?_)
  exact Real.rpow_le_one d.le l (sub_nonneg.mpr h)

theorem Source.unit (a : Source D f α q 1 M) (b : ℝ) : Source D f α b 1 M := by
  simpa only [Real.one_rpow,mul_one] using a.change_weight zero_lt_one b

theorem source_sum {ι : Type} [Fintype ι] {F : ι → Fn}
    (h : ∀ i, Source D (F i) α q r M) :
    Source D (∑ i, F i) α q r (Fintype.card ι * M) := by
  classical
  suffices ∀ s : Finset ι, Source D (∑ i ∈ s, F i) α q r ((s.card:ℝ)*M) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact Source.zero _ _ _ _
  | @insert i t l ih =>
    rw [Finset.sum_insert l,Finset.card_insert_of_notMem l,Nat.cast_succ,add_mul,one_mul,add_comm _ M]
    exact (h i).add ih

theorem Full.second (a : Full D U p.α q r M) :
    Source D (U .zz) p.α (q-2) r M := ⟨a.sup .zz,a.hess⟩

theorem Full.time (a : Full D U p.α q r M) :
    Source D (U .t) p.α (q-2) r M := ⟨a.sup .t,a.rate⟩

end Ricci5.Kummer.Terminal
