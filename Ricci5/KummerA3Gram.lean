import Ricci5.KummerA3MultiplierSpace
import Ricci5.KummerA3Ordinary

/-! # The Gram matrix supplies the inverse action and its uniform norm -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Type*} {V P Γ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [PseudoMetricSpace P] {α D K : ℝ} {G : Z →L[ℝ] Z}

variable {a : Multiplier Z S V P Γ α}

def Gram.action (g : Gram a G D) (e : Z ≃L[ℝ] Z) (h : ∀ z, e z = G z)
    (cost : a.N * (2*D*a.L) ≤ K) :
    Action e.symm.toContinuousLinearMap α K where
  P := P
  V := V
  W := V
  Γ := Γ
  box := a.domain
  input γ z x := a.scale γ • a.read z (a.point γ x)
  output γ z x := a.scale γ • a.read z (a.point γ x)
  matrix γ x := (g.matrix (a.point γ x)).symm.toContinuousLinearMap
  N := a.N
  D := D
  L := a.L
  nn := a.nn
  dn := g.nn
  ln := a.ln
  cost := cost
  source γ z := a.box z γ
  coefficient := g.bound
  norming := a.norm
  rows γ z x _ := by
    let s := a.point γ x
    have inv : a.read (e.symm z) s = (g.matrix s).symm (a.read z s) := by
      apply (g.matrix s).injective
      rw [←g.acts,←h,e.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    change a.scale γ • a.read (e.symm z) s = (g.matrix s).symm (a.scale γ • a.read z s)
    rw [inv,map_smul]

variable {X Y U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace Z]
  {b : Boundary U E Y}

def Ordinary.gram_action (d : Ordinary b X Z) (g : Gram a (d.C.comp d.M) D)
    (cost : a.N * (2*D*a.L) ≤ K) : Action d.problem.G.symm.toContinuousLinearMap α K :=
  g.action d.problem.G (fun _ => rfl) cost

omit [CompleteSpace Y] [CompleteSpace Z] in
theorem Gram.admissible {M : Z →L[ℝ] Y} {C : Y →L[ℝ] Z}
    (g : Gram a (C.comp M) D) : ∀ z, ∃! v, C (M v) = z := g.solve

end Ricci5.Kummer.MovingCap
