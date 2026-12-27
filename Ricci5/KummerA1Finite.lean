import Ricci5.KummerA1Algebra

/-! # Finite sums, products and a common bound for finitely many fields -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


variable {ι : Type*} {A : ι → Scalar}

theorem finite_constant [Finite ι] {p : ι → ℝ → Prop}
    (u : ∀ i x y, p i x → x ≤ y → p i y) (h : ∀ i, ∃ x, p i x) :
    ∃ C, 0 < C ∧ ∀ i, p i C := by
  choose c hc using h
  obtain ⟨b,q⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 1 b,zero_lt_one.trans_le (le_max_left _ _),fun i =>
    u i (c i) _ (hc i) ((q (mem_range_self i)).trans (le_max_right _ _))⟩

theorem bdd_family [Finite ι] (h : ∀ i, B D (A i)) :
    ∃ C, 0 < C ∧ ∀ i, Bdd D (A i) C :=
  finite_constant (p:=fun i C => Bdd D (A i) C)
    (fun _ _ _ f g => f.mono g) (fun i => (h i).imp fun _ j => j.2)
theorem osc_family [Finite ι] (h : ∀ i, H D a (A i)) :
    ∃ C, 0 < C ∧ ∀ i, Osc D (A i) a C :=
  finite_constant (p:=fun i C => Osc D (A i) a C)
    (fun _ _ _ f g => f.mono g) (fun i => (h i).imp fun _ j => j.2)

theorem smooth_sum (s : Finset ι) (f : ∀ i ∈ s, Smooth D (A i)) :
    Smooth D (fun z => ∑ i ∈ s, A i z) :=
  fun z j => ContDiffAt.sum (fun i p => f i p z j)

theorem pd_sum (s : Finset ι) (f : ∀ i ∈ s, Smooth D (A i))
    (i : Dir) {z : Y} (x : z ∈ D) :
    pd i (fun y => ∑ j ∈ s, A j y) z = ∑ j ∈ s, pd i (A j) z :=
  (smooth_sum s f).read i x (HasDerivAt.fun_sum (A:=fun j t => A j (line z (dir i) t))
    (fun j p => (f j p).along i x))

variable [OpenD D]

theorem reg_finset (s : Finset ι) (h : ∀ i ∈ s, Reg D a k (A i)) :
    Reg D a k (fun z => ∑ i ∈ s, A i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reg.const D a k 0
  | @insert i s v ih =>
    simp only [Finset.sum_insert v]
    exact (h i (by simp)).add (ih (fun j p => h _ (Finset.mem_insert_of_mem p)))

theorem reg_sum [Fintype ι] (h : ∀ i, Reg D a k (A i)) :
    Reg D a k (fun z => ∑ i, A i z) :=
  reg_finset Finset.univ (fun i _ => h i)

theorem reg_prod (s : Finset ι) (h : ∀ i ∈ s, Reg D a k (A i)) :
    Reg D a k (fun z => ∏ i ∈ s, A i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reg.const D a k 1
  | @insert i s v ih =>
    simp only [Finset.prod_insert v]
    exact (h i (by simp)).mul (ih (fun j p => h _ (Finset.mem_insert_of_mem p)))

end Ricci5.Kummer.AxisChart
