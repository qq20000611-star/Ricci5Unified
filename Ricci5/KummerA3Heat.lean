import Ricci5.KummerA3Realization
import Ricci5.KummerA3Gram
import Ricci5.KummerA3ModeAction
import Ricci5.KummerA3FlatComparison
import Ricci5.KummerA3DefectBudget

/-! # Projected moving-cap heat inverse with the literal differential expression -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  [∀ n, CompleteSpace (X n)] [∀ n, CompleteSpace (Y n)] [∀ n, CompleteSpace (Z n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {b : ∀ n, Boundary (P n) V (Y n)} {d : ∀ n, Ordinary (b n) (X n) (Z n)}
  {K α : ℝ}
variable {ι H U E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ∀ n, Material (d n).problem ι H}

/-- The hypotheses on the local estimates, model convergence and
    geometric defect are conditional, as in A3. The space X carries
    zero traces and Y is the ambient source space. Both constants
    work simultaneously over all supported sources on the tail. -/
theorem a3_classical [∀ n, Nonempty (A n)] [Fintype ι]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K)
    (q : ∀ n, Physical s m U E α K n)
    (u : Cylinders a (fun n => (d n).problem) K) (geometry : u.Geometry)
    (r : ∀ n, Realization (d n) (m n)) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      ∀ f : Y n, (b n).Away f →
      (∃! h : X n × Z n, (r n).Solves f h.1 h.2) ∧
      ∀ w v, (r n).Solves f w v →
        ‖w‖ + ‖v‖ ≤ C * ‖f‖ ∧
        ‖v‖ ≤ C * ‖f‖ + C * ((⨆ x, s.a n x / s.L n x +
          (s.a n x / s.I n x)^(s.σ+2)) + s.geo n) * ‖w‖ ∧
        v = -(d n).problem.G.symm ((d n).C f + (d n).N w) := by
  obtain ⟨lim,C,hC,n₀,h⟩ := a3_away hal hk q u geometry
  refine ⟨lim,C,hC,n₀,?_⟩
  intro n hn f hf
  obtain ⟨⟨x,hx,uniq⟩,est⟩ := h n hn f hf
  constructor
  · exact ⟨x,((r n).solves_iff _ _ _).mpr hx,fun y hy =>
      uniq y (((r n).solves_iff _ _ _).mp hy)⟩
  intro w v e
  obtain ⟨eq,free⟩ := ((r n).solves_iff _ _ _).mp e
  exact (est w v eq free).2

end Ricci5.Kummer.MovingCap
