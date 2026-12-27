import Ricci5.KummerA5Forward

/-! # Finite heat seeds and perturbations on the whole space and on closed balls -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

structure SeedTheory (p : Params) (b : Pattern) : Prop where
  finite : ∀ A i, FiniteSolution p (seed p b A i)
  terminal : ∀ A i x, seed p b A i .v (p.T,x) = A * b.terminal (p.d i) x
  unique : ∀ U, FiniteSolution p U → ∀ A i, (∀ x, U .v (p.T,x) = A * b.terminal (p.d i) x) →
    ∀ j, EqOn (U j) (seed p b A i j) p.strip
  weighted : ∀ A, Background p b (seed p b A)
  initial : ∀ A i, Initial p b (seed p b A i)

theorem seed_theory (p : Params) (b : Pattern) : SeedTheory p b :=
  ⟨finite_seed p b,seed_trace p b,fun _ v => seed_unique_finite v b,seed_background p b,
    seed_initial p b⟩

structure FixedTheory (p : Params) (b : Pattern) (ι : Type) [Fintype ι] (W : Vector ι) : Prop where
  constant : 0 < threshold p b ι
  fixed : ∀ (P : Coefficients ι) (G L : ℝ), P.Controlled p b G L →
    ∀ v : Forcing p b ι, threshold p b ι * (G+p.R^2*L) < 1 →
      ∃! e : Solution p b ι, Correct W P (values v) e
  equation : ∀ (P : Coefficients ι) (F : ι → Fn) (e : Solution p b ι) (g : Forcing p b ι),
    Represents W P F e g → (Correct W P F e ↔ e = Jvec p b ι g)
  ball : ∀ (P : Solution p b ι → Coefficients ι) (F : Solution p b ι → ι → Fn)
    (G : Solution p b ι → Forcing p b ι) (R K : ℝ), 0 ≤ R →
    BracketOn W P F G (Metric.closedBall 0 R) K →
    ((∀ e, ‖e‖ ≤ R → ‖Jvec p b ι (G e)‖ ≤ R) ∨
      ‖Jvec p b ι (G 0)‖ ≤ (1-‖J p b‖*K)*R) →
    ∃! e, ‖e‖ ≤ R ∧ Correct W (P e) (F e) e

theorem fixed_theory {p : Params} {b : Pattern} {ι : Type} [Fintype ι] {W : Vector ι}
    (h : Background p b W) : FixedTheory p b ι W := by
  refine ⟨threshold_pos _ _ _,fun _ _ _ a => a.fixed h,fun _ _ _ _ u => correct_iff h u,?_⟩
  rintro P F G R K r s (i|i)
  · exact s.ball h r i
  exact s.center_test h r i

structure HeatTheory (p : Params) (b : Pattern) : Prop extends ForwardTheory p b where
  seed : SeedTheory p b
  robust : ∀ A, FixedTheory p b (Fin 2) (Terminal.seed p b A)

theorem heat_theory (p : Params) (b : Pattern) : HeatTheory p b :=
  ⟨forward_theory _ _,seed_theory _ _,fun A => fixed_theory (seed_background _ _ A)⟩

end Ricci5.Kummer.Terminal
