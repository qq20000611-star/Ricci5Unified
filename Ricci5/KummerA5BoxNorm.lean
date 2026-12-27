import Ricci5.KummerA5BoxDeriv
import Ricci5.KummerA5Access

/-! # Exact global plus local Banach norms in the coordinates of the statement -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def SourceBoxes (p : Params) (b : Pattern) (f : Fn) (L : ℝ) :=
  ∀ c, b.atEvent c → ∀ ⦃u⦄, Centre p c u →
    Source (Qbox p.κ) (scaled u (p.ρ c u) f) p.α 0 1 (L*p.ρ c u^p.γ)

def SolutionBoxes (p : Params) (b : Pattern) (U : Jet) (L : ℝ) :=
  ∀ c, b.atEvent c → ∀ ⦃u⦄, Centre p c u →
    BoxDeriv p.κ (rescaled u (p.ρ c u) U) ∧
    Full (Qbox p.κ) (rescaled u (p.ρ c u) U) p.α 0 1 (L*p.ρ c u^p.w)

variable {p : Params} {b : Pattern} {f : Fn} {U : Jet} {M L : ℝ}

theorem source_boxes (k : Fits p) :
    BothF p b f p.γ L ↔ SourceBoxes p b f L :=
  ⟨fun h c i => (localF_coordinates k).mp (h c i),
    fun h c i => (localF_coordinates k).mpr (h c i)⟩

theorem solution_boxes (k : Fits p) (i : Classical p U) :
    BothU p b U p.w L ↔ SolutionBoxes p b U L :=
  ⟨fun h c e _ u => ⟨i.window u k,(localU_coordinates k).mp (h c e) u⟩,
    fun h c e => (localU_coordinates k).mpr fun _ u => (h c e u).2⟩

theorem Y.norm_iff (k : Fits p) (v : Y p b) :
    ‖v‖ ≤ M ↔ ∃ G L : ℝ, 0 ≤ G ∧ 0 ≤ L ∧ G+L ≤ M ∧
      GlobalF p v.src G ∧ SourceBoxes p b v.src L := by
  rw [Space.norm_def]
  let S := sourceSpec p b
  constructor
  · intro g
    exact ⟨_,_,S.outer.nonneg v.outer,S.inner.nonneg v.inner,g,S.outer.at_price v.outer,
      (source_boxes k).mp (S.inner.at_price v.inner)⟩
  rintro ⟨G,L,i,j,g,h,t⟩
  exact (v.norm_le i h j ((source_boxes k).mpr t)).trans g

theorem X.norm_iff (k : Fits p) (v : X p b) :
    ‖v‖ ≤ M ↔ ∃ G L : ℝ, 0 ≤ G ∧ 0 ≤ L ∧ G+L ≤ M ∧
      GlobalU p v.raw G ∧ SolutionBoxes p b v.raw L := by
  rw [Space.norm_def]
  let S := targetSpec p b
  constructor
  · intro g
    exact ⟨_,_,S.outer.nonneg v.outer,S.inner.nonneg v.inner,g,S.outer.at_price v.outer,
      (solution_boxes k v.deriv).mp (S.inner.at_price v.inner)⟩
  rintro ⟨G,L,i,j,g,h,t⟩
  exact (v.norm_le i h j ((solution_boxes k v.deriv).mpr t)).trans g

end Ricci5.Kummer.Terminal
