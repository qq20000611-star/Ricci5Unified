import Ricci5.KummerA2SignBundle

/-! # A2 on all sixteen axes of the marked Kummer product -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

open ProductLattice PeriodMap
variable {L : Submodule ℤ Fiber} [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} {α θ B C τ T N M : ℝ} {s : Parity} {Z : Field}

def MarkedHeat (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L]
    (p : 0 < c) (τ T B α θ C N M : ℝ) (s : Parity) (Z : Field) :=
  ∃ F H : Field, ∃ A U W : Tower,
    Exterior (simultaneous L p) τ T B α θ C N M s F H A U W ∧
    EqOn (F+H) Z (slabFrom τ T) ∧
    EquationFrom τ T ((A+W)+(U-W)) Z ∧
    (∀ V, Forward (simultaneous L p) (T-τ) V (clock τ Z) →
      EqOn (V []) (reset τ ((A+W)+(U-W)) []) (slab (T-τ))) ∧
    Descended L c s (A+W) ∧ Descended L c s (U-W)

theorem HeatSplit.marked {p : 0 < c}
    (h : HeatSplit (simultaneous L p) τ T B α θ C N M s Z) :
    MarkedHeat L p τ T B α θ C N M s Z := by
  obtain ⟨F,H,A,U,W,g,d,e,u⟩ := h
  exact ⟨F,H,A,U,W,g,d,e,u,ProductLattice.descends L p g.evenOdd.1,
    ProductLattice.descends L p g.evenOdd.2⟩

/-- One and the same split on the whole torus, without assuming invariance
    under translations by half periods. -/
theorem a2_kummer (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L]
    (p : 0 < c) (b : Collar) {β : ℝ} (t : τ ≤ T)
    (a : 0 < α) (q : 0 < β) (u : α+β < 1) :
    let D := simultaneous L p
    (∀ x, D.radius.ρ x = 0 ↔ ∃! i : Tip, fixedTip L i = transverse L x) ∧
    (∀ i : Tip, ∃ x : E, x 0 = 0 ∧ transverse L x = fixedTip L i ∧
      D.radius.ρ x = 0 ∧ orbifoldMap L (transverse L x) = tipPoint i) ∧
    ∃ B C : ℝ, 0 < B ∧ T-τ ≤ B^2 ∧ 0 < C ∧
      ∀ (s : Parity) (Z : Field) (N M : ℝ),
        SumSpace D b (T-τ) α (α+β) N M (clock τ Z) →
        Lift D (T-τ) s (clock τ Z) →
        MarkedHeat L p τ T B α (α+β) C N M s Z := by
  obtain ⟨B,C,d,h,k,f⟩ := a2_sum _ b (simultaneous_stable L p) t a q u
  exact ⟨sixteen L p,every L p,B,C,d,h,k,fun s Z N M e g => (f s Z N M e g).marked⟩

end Ricci5.Kummer.AxisHeat
