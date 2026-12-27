import Ricci5.KummerA2SumSpace

/-! # A2 on a periodic sum space with a prescribed total forcing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

variable {b : Collar} {Z : Field} {τ B C : ℝ}

/-- Z is written in the original time. The estimates and Whitney traces
    belong to the chosen splitting. The equation and uniqueness concern Z. -/
def HeatSplit (L : Cover) (τ T B α θ C N M : ℝ) (c : Parity) (Z : Field) :=
  ∃ F H : Field, ∃ A U W : Tower, Exterior L τ T B α θ C N M c F H A U W ∧
    EqOn (F+H) Z (slabFrom τ T) ∧
    EquationFrom τ T ((A+W)+(U-W)) Z ∧
    ∀ V, Forward L (T-τ) V (clock τ Z) →
      EqOn (V []) (reset τ ((A+W)+(U-W)) []) (slab (T-τ))

theorem Exterior.combine {A U W : Tower} (h : Exterior L τ T B α θ C N M c F H A U W)
    (e : EqOn (clock τ F+clock τ H) (clock τ Z) (slab (T-τ))) :
    HeatSplit L τ T B α θ C N M c Z := by
  have k : EqOn (F+H) Z (slabFrom τ T) := by
    intro z hz
    simpa only [clock,Pi.add_apply,Function.comp_apply,shift_inv] using e (elapsed_slab hz)
  refine ⟨F,H,A,U,W,h,k,⟨h.solution.jets,h.solution.initial,h.solution.equation.trans k⟩,?_⟩
  intro V v
  rw [reset_add,reset_add,reset_sub]
  exact h.elapsed.unique V ⟨⟨v.derivatives,v.initial,v.equation.trans e.symm⟩,v.continuous,v.periodic⟩

theorem clock_right (τ : ℝ) (f : Field) : clock τ (clock (-τ) f) = f := by
  simpa only [neg_neg] using clock_inv (-τ) f

theorem a2_sum (L : Cover) (b : Collar) (a : L.Stable) {τ T α β : ℝ}
    (t : τ ≤ T) (p : 0 < α) (q : 0 < β) (u : α+β < 1) :
    ∃ B C : ℝ, 0 < B ∧ T-τ ≤ B^2 ∧ 0 < C ∧
      ∀ (c : Parity) (Z : Field) (N M : ℝ),
        SumSpace L b (T-τ) α (α+β) N M (clock τ Z) →
        Lift L (T-τ) c (clock τ Z) →
        HeatSplit L τ T B α (α+β) C N M c Z := by
  obtain ⟨B,C,d,e,k,heat⟩ := a2 L b t p q u
  refine ⟨B,C,d,e,k,?_⟩
  intro c Z N M s h
  obtain ⟨F,H,G,r,t',v,w,eq⟩ := s.characters a h
  specialize heat c (clock (-τ) F) (clock (-τ) H) (fun i => clock (-τ) (G i)) N M
  simp only [clock_right] at heat
  obtain ⟨A,U,W,g⟩ := heat r t' v w
  exact g.combine (by simpa only [clock_right] using! eq)

end Ricci5.Kummer.AxisHeat
