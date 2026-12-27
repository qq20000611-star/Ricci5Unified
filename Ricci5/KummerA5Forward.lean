import Ricci5.KummerA5PowerTest

/-! # The common forward inverse, its actual Duhamel formula and the prescribed initial trace -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- The solution map and all coefficient maps are continuous linear maps.
Time is the first component of a point. No initial datum is supplied. -/
structure ForwardTheory (p : Params) (b : Pattern) : Prop where
  source_complete : CompleteSpace (Y p b)
  solution_complete : CompleteSpace (X p b)
  norm_pos : 0 < ‖J p b‖
  vector_norm : ∀ (ι : Type) [Fintype ι] [Nonempty ι], ‖Jvec p b ι‖ = ‖J p b‖
  solves : ∀ v : Y p b, Solves p b v.src (J p b v).raw
  unique : ∀ (v : Y p b) (w : X p b), w = J p b v ↔
    (fun x => w.raw .v (p.t₀,x)) ∈ Submodule.span ℝ (harmonics p b) ∧
    EqOn (heat p w.raw) v.src p.strip
  initial : ∀ v : Y p b, synth p b (initialMap p b v) =
    fun x => (J p b v).raw .v (p.t₀,x)
  bound : ∀ v : Y p b, ‖J p b v‖ ≤ ‖J p b‖ * ‖v‖
  scaled : Fits p → ∀ v : Y p b, SolutionBoxes p b (J p b v).raw (‖J p b‖ * ‖v‖)
  pointwise : ∀ c, b.atEvent c → ∀ (v : Y p b) (u : Point), u ∈ p.strip → p.ρ c u < p.R →
    ∀ i, |(J p b v).raw i u| ≤ ‖J p b‖ * ‖v‖ * p.ρ c u ^ (p.w-deg i)
  formula : ∀ (v : Y p b) (u : Point), u ∈ p.strip →
    (J p b v).raw .v u = periodJet p v.src u 0 + fourier p b (terminalMap p b v) 0 u
  coefficients : ∀ c, b.atEvent c → ∀ v : Y p b, ∀ i : Fin (p.k+1),
    IntegrableOn (periodSource p v.src (event p c) i) (turn (Ico p.t₀ p.T)) ∧
    momentMap p b c v i = periodJet p v.src (event p c) i
  mixed : ∀ c, b.atEvent c → ∀ v : Y p b,
    MixedZero p c (expansion p c (momentMap p b c v) 0) (fourier p b (terminalMap p b v) 0)
  interpolate : ∀ c, b.atEvent c → ∀ v : Y p b, ∀ y : Coeff p,
    Cancels p c v.src (fourier p b y) ↔ y = terminalMap p b v

theorem forward_theory (p : Params) (b : Pattern) : ForwardTheory p b := by
  refine ⟨inferInstance,inferInstance,J_norm_pos _ _,fun ι _ _ => Jvec_norm_eq p b ι,
    J_solves,?_,initial_formula,J_bound,?_,fun _ a v _ m l i => J_pointwise a v m l i,
    ?_,?_,fun _ a => J_mixed a,fun _ a => terminal_unique a⟩
  · intro v w
    rw [J_iff,initial_span]
  · intro h v
    exact (solution_boxes h (J p b v).deriv).mp ((J p b v).near.mono (J_bound _))
  · intro v u m
    have l := (v.global.absolute_jet (norm_nonneg _) m (j:=0) (by decide)).period_integral v.circ
    rw [←l.2,J_gaussian v m,(v.global.integral (norm_nonneg _) m).2]
  intro c a v i
  obtain ⟨_,_,h⟩ := v.datum.strong a
  rw [momentMap_apply a]
  exact (h.terminal_absolute (show i.val ≤ p.k by omega)).period_integral v.circ

end Ricci5.Kummer.Terminal
