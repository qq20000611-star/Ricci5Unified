import Ricci5.KummerPeriodMetric

/-! Pointwise form of the period variation. In the chosen orientation
the right quaternion matrices are self-dual. We use the two wedge
identities directly, once at the moving metric and once at the initial
metric, so the volume derivative cancels before integration. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric
open scoped Matrix.Norms.Operator
variable {t : ℝ} {g A : ℝ → Mat4} {v D B : Mat4}

/-- Wedge coefficient in the fixed, negatively oriented coordinate
order, so that the parallel right quaternion triple is positive. -/
def wedge (A B : Mat4) :=
  -(A 0 1*B 2 3-A 0 2*B 1 3+A 0 3*B 1 2+A 1 2*B 0 3-A 1 3*B 0 2+A 2 3*B 0 1)

def PositiveForm (g : Mat4) (ρ : ℝ) (A : Mat4) : Prop :=
  Aᵀ= -A ∧ ∀ Z : Mat4, Zᵀ= -Z → wedge A Z=weighted g A Z ρ

def NegativeForm (B : Mat4) : Prop :=
  Bᵀ= -B ∧ ∀ Z : Mat4, Zᵀ= -Z → wedge Z B= -pair Z B

theorem wedge_deriv {ρ : ℝ → ℝ} {k : ℝ} (g0 : g t=1) (dg : HasDerivAt g v t)
    (s : vᵀ=v) (dA : HasDerivAt A D t) (unit : ρ t=1) (dr : HasDerivAt ρ k t)
    (pos : ∀ᶠ r in 𝓝 t, PositiveForm (g r) (ρ r) (A r)) (neg : NegativeForm B) :
    HasDerivAt (fun r => wedge (A r) B) (-(tensorPair v (J (A t) B))/2) t := by
  have w := pos.self_of_nhds
  have x : (fun r => wedge (A r) B)=ᶠ[𝓝 t] (fun r => weighted (g r) (A r) B (ρ r)) :=
    pos.mono fun _ p => p.2 _ neg.1
  have y : (fun r => wedge (A r) B)=ᶠ[𝓝 t] (fun r => -test B (A r)) :=
    pos.mono fun _ p => neg.2 _ p.1
  have orth : pair (A t) B=0 := by
    have e := w.2 _ neg.1
    rw [neg.2 _ w.1,g0,unit,weighted,raised,inv_one,Matrix.one_mul,Matrix.mul_one,one_mul] at e
    linarith
  have u := (weighted_jet g0 dg s dA w.1 neg.1 orth unit dr).congr_of_eventuallyEq x
  have z : HasDerivAt (fun r => wedge (A r) B) (-(pair D B)) t :=
    ((test B).hasFDerivAt.comp_hasDerivAt t dA).neg.congr_of_eventuallyEq y
  exact z.congr_deriv (by linarith [u.unique z])

theorem skew_entry {M : Mat4} (h : Mᵀ= -M) (i j) : M j i= -M i j :=
  congrFun (congrFun h i) j

theorem negative_quaternion (b : Fin 3 → ℝ) : NegativeForm (quaternionMatrix b) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]
  · intro Z z
    simp [wedge,pair,tensorPair,quaternionMatrix,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    rw [skew_entry z 0 1,skew_entry z 0 2,skew_entry z 0 3,skew_entry z 1 2,
      skew_entry z 1 3,skew_entry z 2 3]
    ring

theorem positive_quaternion (b : Fin 3 → ℝ) :
    PositiveForm 1 1 (rightQuaternion b) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rightQuaternion]
  · intro Z z
    simp [wedge,weighted,raised,pair,tensorPair,rightQuaternion,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    rw [skew_entry z 0 1,skew_entry z 0 2,skew_entry z 0 3,skew_entry z 1 2,
      skew_entry z 1 3,skew_entry z 2 3]
    ring

end Ricci5.PeriodMoments.PeriodForm
