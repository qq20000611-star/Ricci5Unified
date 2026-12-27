import Ricci5.KummerA3DefectLimit
import Ricci5.CapGeometricDefect
import Ricci5.KummerA3Scales

/-! # Uniform use in the inverse theorem and an explicit escaping-shell tail -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {I : ℕ → Type*} {σ K : ℝ}
namespace ShellDefect
variable (e : ShellDefect I σ K)

theorem normalized (n : ℕ) (i : I n) (j : ℕ) :
    e.mass n i j = normalizedDefect σ (e.box n i).a j (e.d n i j) := by
  rw [e.rewrite,defect_rescaling (e.box n i).pos]
  ring

theorem escaping (n : ℕ) (i : I n) (N : ℕ) :
    (∑' j, e.mass n i (N+j)) ≤ K*(ratio σ/4)^N/(1-ratio σ/4) := by
  have h := defect_tail (e.box n i).pos e.positive (C:=K) (e.d n i)
    (fun j => ⟨e.nonneg n i j,e.global n i j⟩) N
  simpa only [←e.normalized,Real.norm_of_nonneg (e.nn _ _ _)] using h

theorem exact (v : ∀ n i j, e.d n i j = 0) (n : ℕ) : e.budget n = 0 := by
  have w (j : ℕ) : e.envelopeAt n j = 0 := by
    refine (e.envelope_le _ _ le_rfl fun i => ?_).antisymm (e.envelope_nn _ _)
    rw [e.rewrite,v,mul_zero,mul_zero]
  simp [budget,w]

def scales {D : ℕ → Type*} (s : Scales D) : Scales D :=
  {s with geo := e.budget, nonneg := e.budget_nn, defect := e.limit}

theorem physical {D : ℕ → Type*} (s : Scales D) (h : s.σ = σ) (n : ℕ) (i : I n) :
    ∃ t : Defect (e.box n i) s.σ ((e.scales s).geo n), t.d = e.d n i := by
  rw [h]
  exact ⟨e.defect n i,rfl⟩

end ShellDefect

end Ricci5.Kummer.MovingCap
