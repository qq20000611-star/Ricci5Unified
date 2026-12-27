import Ricci5.KummerA3Application
import Ricci5.KummerA3Supports
import Ricci5.KummerA3Ordinary

/-! # A3 with the support condition in the full source space -/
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

/-- The usual Dirichlet map only solves compatible data on each strip.
    The estimate below is in the ambient Y norm, on all sources off the
    lateral face. The admissible collar width can depend on f and n. -/
theorem a3_away [∀ n, Nonempty (A n)]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K)
    (q : ∀ n, Physical s m U E α K n)
    (u : Cylinders a (fun n => (d n).problem) K) (geometry : u.Geometry) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      ∀ f : Y n, (b n).Away f →
      (∃! r : X n × Z n, (d n).P r.1 = f + (d n).M r.2 ∧ (m n).constraint r.1) ∧
      ∀ w v, (d n).P w = f + (d n).M v → (m n).constraint w →
        (b n).Away ((d n).P w) ∧ ‖w‖ + ‖v‖ ≤ C * ‖f‖ ∧
        ‖v‖ ≤ C * ‖f‖ + C * s.ε n * ‖w‖ ∧
        v = -(d n).problem.G.symm ((d n).C f + (d n).N w) := by
  obtain ⟨lim,C,hC,n₀,h⟩ := a3 hal hk q u geometry
  refine ⟨lim,C,hC,n₀,?_⟩
  intro n hn f hf
  obtain ⟨⟨r,⟨sol,free⟩,uniq⟩,est⟩ := h n hn ⟨f,hf.mem⟩
  constructor
  · refine ⟨r,⟨((d n).equation hf _ _).mp sol,free⟩,?_⟩
    exact fun s hs => uniq s ⟨((d n).equation hf _ _).mpr hs.1,hs.2⟩
  intro w v eq e
  have physical := ((d n).equation hf w v).mpr eq
  obtain ⟨full,mu⟩ := est w v physical e
  exact ⟨eq.symm ▸ hf.add ((d n).modes v),full,mu,(m n).formula ⟨physical,e⟩⟩

end Ricci5.Kummer.MovingCap
