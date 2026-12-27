import Ricci5.KummerClosure

open Ricci5 Set Filter Topology

example : ¬ ScalarExtensionCriterion := scalar_extension_criterion_false

example : letI : Kummer.FlatShape := Kummer.squareShape
    Kummer.KummerK3 ∧ FiniteMaximalBoundedScalarOn (Kummer.Resolved × Circle) :=
  Kummer.square_counterexample

example : letI : Kummer.FlatShape := Kummer.squareShape
    ∃ (T : ℝ) (_ : 0 < T) (g : ChartRicciFlow Kummer.FiveManifold T),
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |g.scalar t x| ≤ B) ∧
      (∀ A : ℝ, ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ ∃ x, A < g.riemannNorm t x) ∧
      ¬ ∃ U : ℝ, T < U ∧ ∃ e : ChartRicciFlow Kummer.FiveManifold U,
        ∀ᶠ t in 𝓝[<] T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target := by
  let _ : Kummer.FlatShape := Kummer.squareShape
  obtain ⟨T,h,g,b,v,-⟩ := Kummer.finite_maximal_bounded_scalar
  exact ⟨T,h,g,b,g.late_points h v,g.no_late_extension h v⟩

#print axioms Ricci5.Kummer.closed_solution
#print axioms Ricci5.closed_five_intrinsic
#print axioms Ricci5.closed_five_counterexample
#print axioms Ricci5.scalar_extension_criterion_false
