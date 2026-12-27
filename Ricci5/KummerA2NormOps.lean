import Ricci5.KummerA2Norms

/-! # Algebra, order reduction and restriction of parabolic estimates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {D D' : Set Y} {V W : Tower} {F : Field} {a p M N : ℝ} {k : ℕ}

theorem Estimate.restrict {A : ℕ → ℝ} (h : Estimate D V k p A M) (e : D' ⊆ D) :
    Estimate D' V k p A M :=
  ⟨fun w j => (h.sup w j).restrict e,fun w j => (h.top w j).restrict e,
    fun w j => (h.time w j).restrict e⟩

theorem whole_mono (h : Whole D V k p M) (e : M ≤ N) : Whole D V k p N :=
  ⟨fun w j => (h.sup w j).mono e,fun w j => (h.top w j).mono e,
    fun w j => (h.time w j).mono e⟩

theorem whole_add (h : Whole D V k p M) (e : Whole D W k p N) :
    Whole D (V+W) k p (M+N) :=
  ⟨fun w j => (h.sup w j).add (e.sup w j),fun w j => (h.top w j).add (e.top w j),
    fun w j => (h.time w j).add (e.time w j)⟩

theorem whole_sub (h : Whole D V k p M) (e : Whole D W k p N) :
    Whole D (V-W) k p (M+N) :=
  ⟨fun w j => (h.sup w j).sub (e.sup w j),fun w j => (h.top w j).sub (e.top w j),
    fun w j => (h.time w j).sub (e.time w j)⟩

theorem two_ends {u v h : ℝ} (j : 0 < h) (l : 0 ≤ a) (q : a ≤ p) (c : 0 ≤ M)
    (x : |u| ≤ M) (y : |v| ≤ M) (e : |u-v| ≤ M * h^p) :
    |u-v| ≤ 2 * M * h^a := by
  rcases le_total h 1 with r|r
  · exact e.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge j r q)
      (by positivity) (by positivity))
  exact (abs_sub _ _).trans ((add_le_add x y).trans (by
    rw [←two_mul]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow r l)))

theorem whole_lower (h : Whole D V k p M) (l : 0 < a) (q : a ≤ p) (c : 0 ≤ M) :
    Whole D V k a (2*M) := by
  refine ⟨fun w j => (h.sup w j).mono (by linarith),?_,?_⟩
  · intro w j z x y t b r e
    have v := h.sup w j.le
    exact two_ends r l.le q c (v y t) (v z x) (h.top w j x t r e)
  · intro w j z x y t b r e f
    have v := h.sup w (by omega)
    exact two_ends r (by linarith) (add_le_add_right q 1) c (v y t) (v z x)
      (h.time w j x t r e f)

theorem whole_shift (h : Whole D V k p M) (u : Word) (e : degree u ≤ k) :
    Whole D (fun w => V (w++u)) (k-degree u) p M := by
  refine ⟨fun w j => h.sup _ ?_,fun w j => h.top _ ?_,fun w j => h.time _ ?_⟩ <;>
    rw [degree_append] <;> omega

end Ricci5.Kummer.AxisHeat
