import Ricci5.KummerA6Coercive

/-! # Energy differentiation from smooth separated tests on an elliptic system -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Divergence
open Young
open scoped RealInnerProductSpace
variable {H J Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {a b t γ C D η M N : ℝ} {ι : J →L[ℝ] H} {G : J →L[ℝ] Z} {u v : ℝ → J}

variable {L : System J H Z}

/-- Only separated tests are required. The dense subset can differ between solutions. -/
structure Solution (L : System J H Z) (a b : ℝ) (u : ℝ → J) : Prop where
  strong : ContinuousOn u (Icc a b)
  time : ∃ γ C, 1 < γ+γ ∧ Path a b γ C (L.inc ∘ u)
  equation : ∃ s : Set J, Dense s ∧ ∀ w ∈ s,
    Time.Weak a b (fun t => ⟪L.inc w,L.inc (u t)⟫)
      (fun t => ⟪L.potential t (L.inc (u t)), L.inc w⟫ +
        ⟪L.drift t (L.grad (u t)), L.inc w⟫ -
        ⟪L.principal t (L.grad (u t)), L.grad w⟫ + L.source t w)

theorem Solution.test (q : Solution L a b u) (k : Regular L a b) (i : a ≤ b) :
    Tested a b pair L.inc (L.inc ∘ u) (L.rhs u) := by
  obtain ⟨s,d,h⟩ := q.equation
  exact Tested.of_dense d i (L.inc.continuous.comp_continuousOn q.strong)
    (k.rhs q.strong) h

theorem Solution.deriv (q : Solution L a b u) (r : Solution L a b v)
    (k : Regular L a b) (i : t ∈ Ioo a b)
    (p : 1 < γ+γ) (h : Path a b γ C (L.inc ∘ u)) (j : Path a b γ D (L.inc ∘ v)) :
    HasDerivAt (fun s => ‖L.inc (u s - v s)‖^2)
      (2 * (L.rhs u t - L.rhs v t) (u t-v t)) t := by
  have l := (i.1.trans i.2).le
  obtain ⟨d,e⟩ := (q.test k l).diff (r.test k l) l h j
  have z := d.square e p (q.strong.sub r.strong) (energy L.inj) i
  have w (x : H) : pair x x = ‖x‖^2 := real_inner_self_eq_norm_sq _
  simp only [w,Pi.sub_apply] at z
  exact z

end Divergence

end Ricci5.A6
