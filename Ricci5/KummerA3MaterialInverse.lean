import Ricci5.KummerA3MaterialEquation

/-! # The moving-cap inverse expressed in pointwise charts and material integrals -/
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
open scoped RealInnerProductSpace
open Fibre
variable {U E : Type} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure U} [IsFiniteMeasure μ] {ι : Type*}
variable {m : ∀ n, Model (d n).problem ι μ E}

/-- The problem is linear on compatible data. The solution maps are
    selected before the supported forcing. No uniform bound on the
    ordinary inverse is assumed. -/
theorem a3_material [∀ n, Nonempty (A n)] [Fintype ι]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K) (q : ∀ n, SliceData s m α K n)
    (u : Cylinders a (fun n => (d n).problem) K) (geometry : u.Geometry)
    (r : ∀ n, Realization (d n) (m n).material) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      ∃ (W : (b n).compatible →L[ℝ] X n) (R : (b n).compatible →L[ℝ] Z n),
      ∀ (f : Y n) (hf : (b n).Away f),
      (∃! h : X n × Z n, Fibre.Solves (r n) f h.1 h.2) ∧
      Fibre.Solves (r n) f (W ⟨f,hf.mem⟩) (R ⟨f,hf.mem⟩) ∧
      ∀ w v, Fibre.Solves (r n) f w v →
        ‖w‖ + ‖v‖ ≤ C * ‖f‖ ∧
        ‖v‖ ≤ C * ‖f‖ + C * ((⨆ x, s.a n x / s.L n x +
          (s.a n x / s.I n x)^(s.σ+2)) + s.geo n) * ‖w‖ ∧
        v = -(d n).problem.G.symm ((d n).C f + (d n).N w) := by
  obtain ⟨lim,B,hB,n₀,h⟩ := inverse_of_slices hal hk q u geometry
  let D := constant K s.σ
  refine ⟨lim,max B D,hB.trans_le (le_max_left _ _),n₀,?_⟩
  intro n hn
  obtain ⟨W,R,e⟩ := h n hn
  refine ⟨W,R,?_⟩
  intro f hf
  let g : (b n).compatible := ⟨f,hf.mem⟩
  obtain ⟨sol,only,bd,mu,eq⟩ := e g
  have y := (Fibre.solution (r n) hf _ _).mpr sol
  have unique (w v) (j : Fibre.Solves (r n) f w v) : w = W g ∧ v = R g :=
    only _ _ ((Fibre.solution (r n) hf _ _).mp j)
  refine ⟨⟨(W g,R g),y,?_⟩,y,?_⟩
  · rintro ⟨w,v⟩ j
    exact Prod.ext (unique w v j).1 (unique w v j).2
  intro w v j
  obtain ⟨rfl,rfl⟩ := unique w v j
  exact ⟨bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    mu.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right B D) (s.nn n)) (norm_nonneg _))),eq⟩

end Ricci5.Kummer.MovingCap
