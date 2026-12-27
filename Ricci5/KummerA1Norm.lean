import Ricci5.KummerA1Lower

/-! # Equivalence with the two-seminorm parabolic convention of A1 -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


variable {M S T R : ℝ}

theorem clock_of_norm (p : Fraction a) (f : Smooth D F) (v : Convex ℝ D)
    (h : Whole D (jet F) k a M) (j : degree w < k) : Kt D a (jet F w) := by
  by_cases l : degree w+1=k
  · exact Kt.of_bound (h.time _ l)
  exact tick_of_dt p v (f.word w) (B.of_bound (h.sup w j.le))
    (B.of_bound (h.sup (none::w) (by rw [degree_cons,cost]; omega)))

theorem reg_of_norm (p : Fraction a) (f : Smooth (cyl S T R) F)
    (h : Whole (cyl S T R) (jet F) k a M) : Reg (cyl S T R) a k F := by
  have c {w : Word} := clock_of_norm (w:=w) p f (cyl_convex _ _ _) h
  refine ⟨f,?_,fun _ j => c j⟩
  intro w j
  have b := B.of_bound (h.sup w j)
  refine ⟨b,?_⟩
  rcases j.eq_or_lt with l|l
  · exact H.of_bound (h.top w l)
  exact osc_of_grad p (f.word w) b (c l)
    (fun i => B.of_bound (h.sup (some i::w) (by rw [degree_cons,cost]; omega)))

theorem word_constant {P : Word → ℝ → Prop}
    (u : ∀ w x y, P w x → x ≤ y → P w y)
    (h : ∀ w, degree w ≤ k → ∃ x, P w x) :
    ∃ C, 0 < C ∧ ∀ w, degree w ≤ k → P w C := by
  let W := {w : Word | degree w ≤ k}
  have : Finite W := finite_degree k
  obtain ⟨C,c,j⟩ := finite_constant (ι:=W) (p:=fun w => P w.val)
    (fun w => u w.val) (fun w => h w.val w.property)
  exact ⟨C,c,fun w l => j ⟨w,l⟩⟩

theorem Reg.norm (f : Reg D a k F) : ∃ C, 0 < C ∧ Whole D (jet F) k a C := by
  let A (w : Word) (C : ℝ) := Bdd D (jet F w) C ∧ Osc D (jet F w) a C ∧
    (degree w < k → Tick D (jet F w) (1+a) C)
  have e (w : Word) (j : degree w ≤ k) : ∃ C, A w C := by
    obtain ⟨b,_,l⟩ := (f.base w j).b
    obtain ⟨m,_,q⟩ := (f.base w j).h
    by_cases v : degree w < k
    · obtain ⟨n,_,t⟩ := f.clock w v
      exact ⟨max (max b m) n,l.mono ((le_max_left _ _).trans (le_max_left _ _)),
        q.mono ((le_max_right _ _).trans (le_max_left _ _)),fun _ => t.mono (le_max_right _ _)⟩
    exact ⟨max b m,l.mono (le_max_left _ _),q.mono (le_max_right _ _),fun p => (v p).elim⟩
  obtain ⟨C,c,h⟩ := word_constant (P:=A)
    (fun _ _ _ b t => ⟨b.1.mono t,b.2.1.mono t,fun l => (b.2.2 l).mono t⟩) e
  exact ⟨C,c,fun w j => (h w j).1,fun w j => (h w j.le).2.1,
    fun w j => (h w (by omega)).2.2 (by omega)⟩

end Ricci5.Kummer.AxisChart
