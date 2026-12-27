import Ricci5.KummerA3Lift

/-! # The punctured quotient and the outer Dirichlet face -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
namespace Flat
open Hopf FlatCone FlatHeat
variable {D : ℕ → Type*} {p : Probe D} {d : ∀ n, D n} {φ : ℕ → ℕ}
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {c σ R C B : ℝ}

namespace Lift
variable {a : Lift p E W σ}

def Neck (a : Lift p E W σ) : Prop :=
  ∃ R : ℝ, a.m ≤ R ∧ (∀ᶠ n in atTop, mass (a.points n) ∈ Icc a.m R) ∧
    ∀ B ≥ R, a.Control B (a.C * B ^ (-σ/2))

def Edge (a : Lift p E W σ) : Prop :=
  a.m ≤ 1 ∧ (∀ᶠ n in atTop, mass (a.points n) ∈ Icc a.m 1) ∧ a.Control 1 0

theorem witness (a : Lift p E W σ) (pos : 0 < σ) (lt : σ < 2) (hv : a.Neck ∨ a.Edge)
    (h : Null p d) : Nonempty (FlatWitness (fun n => p.value n (d n))) := by
  choose l hl eq using fun n => exists_dual_vector'' ℝ (a.field n (d n) (0,0,a.points n))
  have exp : -σ/2 < 0 := by linarith
  refine ⟨{ field := fun n => l n ∘ a.field n (d n), points := a.points
            c := a.c, d := -σ/2, C := a.C, m := a.m, D := a.A
            diffusion := a.diffusion.le, weight := by linarith
            decay := exp, bound := a.bound, away := a.away, scale := a.scale
            project := ?_, boxes := ?_ }⟩
  · filter_upwards [a.reads] with n hn
    simpa only [Function.comp_apply,eq] using! (hn (d n) :
      p.value n (d n) ≤ a.A * ‖a.field n (d n) (0,0,a.points n)‖)
  · rcases hv with ⟨R,hR,mark,ctrl⟩ | ⟨m,mark,ctrl⟩
    · exact cone_faces a.away hR exp a.bound mark (fun B hB => windows (ctrl B hB) h l hl)
    · exact fun b hb => ⟨1,0,m,le_rfl,hb,mark,windows ctrl h l hl⟩

theorem vanish (a : Lift p E W σ) (pos : 0 < σ) (lt : σ < 2) (hv : a.Neck ∨ a.Edge) :
    p.Vanish := by
  intro v h
  obtain ⟨w⟩ := a.witness pos lt hv h
  exact ⟨id,strictMono_id,w.vanish (fun n => p.nonneg n (v n))⟩

end Lift

inductive Comparison (p : Probe D) (σ : ℝ) (outer : Bool) : Prop
  | chart {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup W] [NormedSpace ℝ W] (a : Lift p E W σ)
      (face : if outer then a.Edge else a.Neck)

theorem Comparison.vanish {outer : Bool} (w : Comparison p σ outer) (pos : 0 < σ)
    (lt : σ < 2) : p.Vanish := by
  cases w with
  | chart a face =>
    refine a.vanish pos lt ?_
    split at face
    · exact Or.inr face
    · exact Or.inl face

end Flat
end Ricci5.Kummer.MovingCap
