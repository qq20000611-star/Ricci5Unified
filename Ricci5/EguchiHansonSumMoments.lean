import Ricci5.CapMaterialConstraint
import Ricci5.EguchiHansonPhysicalBox

/-! Recover the global material pairing by summing physical integrals.
Only the contracted integrand must agree on each shell. In particular,
powers of the shell radius may be moved between the two arguments. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}

variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α Q W : ℝ}

open Ricci5.PeriodMoments.Material
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Interaction
variable {j : ℕ} {q : Fin 3 → Lp E 2 (chartVol ha)} {u : Lp E 2 (chartVol ha)} {x : P}

def Represents (p : Interaction ha S α j Q W) (x : P)
    (q : Fin 3 → Lp E 2 (chartVol ha)) (u : Lp E 2 (chartVol ha)) : Prop :=
  ∀ i, ∀ᵐ y ∂(chartVol ha).restrict (ringSet a j),
    ⟪p.q i x y,p.w x y⟫=⟪q i y,u y⟫

theorem Represents.entry {p : Interaction ha S α j Q W} (h : p.Represents x q u) (i) :
    p.projection x i=∫ y in ringSet a j, ⟪q i y,u y⟫ ∂chartVol ha :=
  integral_congr_ae (h i)

theorem sum {Q W : ℕ → ℝ} {p : ∀ j, Interaction ha S α j (Q j) (W j)}
    (h : ∀ j, (p j).Represents x q u) :
    HasSum (fun j => (p j).projection x) (testMap q u) := by
  apply Pi.hasSum.mpr
  intro i
  have l := hasSum_integral_iUnion (measurable_ring a) (rings_disjoint ha)
    (L2.integrable_inner (𝕜:=ℝ) (q i) u).integrableOn
  rw [rings_cover ha,setIntegral_univ] at l
  rw [testMap_integral]
  simpa only [fun j => (h j).entry i] using l

theorem two {Q' W' : ℝ} {p : Interaction ha S α j Q W}
    {r : Interaction ha S α (j+1) Q' W'}
    (hp : p.Represents x q u) (hr : r.Represents x q u)
    (cut : ∀ i, ∀ᵐ y ∂chartVol ha, y∉ringSet a j ∪ ringSet a (j+1) → q i y=0) :
    p.projection x+r.projection x=testMap q u := by
  funext i
  rw [Pi.add_apply,hp.entry i,hr.entry i,testMap_integral]
  have m := L2.integrable_inner (𝕜:=ℝ) (q i) u
  have d : Disjoint (ringSet a j) (ringSet a (j+1)) := rings_disjoint ha (Nat.ne_of_lt (Nat.lt_succ_self j))
  rw [← setIntegral_union d (measurable_ring _ _) m.integrableOn m.integrableOn]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [cut i] with y hy
  intro h
  rw [hy h,inner_zero_left]

end Interaction

end ShellTests

end Ricci5.EguchiHanson.Link
