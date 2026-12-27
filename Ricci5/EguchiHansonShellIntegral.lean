import Ricci5.EguchiHansonAxialGram

/-! Hölder estimates for the three integrals over each physical shell,
with the volume of the actual reference chart. Densities include the
Jacobian ratio to the fixed reference measure. -/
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


def shellRadius (a : ℝ) (j : ℕ) := a*2^j
def volumeFactor := Real.pi^2*16

theorem volumeFactor_pos : 0<volumeFactor := by unfold volumeFactor; positivity

theorem finite_shell (ha : 0<a) (j) : chartVol ha (ringSet a j)≠⊤ :=
  ne_of_lt ((ring_volume ha j).trans_lt ENNReal.ofReal_lt_top)

theorem volume_shell (ha : 0<a) (j) :
    (chartVol ha).real (ringSet a j) ≤ volumeFactor*(shellRadius a j)^4 := by
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ring_volume ha j)
  rw [ENNReal.toReal_ofReal (by unfold shellFactor; positivity)] at b
  apply b.trans_eq
  unfold volumeFactor shellRadius shellFactor
  ring

structure Interaction (ha : 0<a) (S : Set P) (α : ℝ) (j : ℕ) (Q W : ℝ) where
  q : Fin 3 → P → OpenChart → Columns
  w : P → OpenChart → Columns
  qm : ∀ i x, x∈S → AEStronglyMeasurable (q i x) ((chartVol ha).restrict (ringSet a j))
  wm : ∀ x∈S, AEStronglyMeasurable (w x) ((chartVol ha).restrict (ringSet a j))
  test : ∀ i, ∀ᵐ v ∂(chartVol ha).restrict (ringSet a j), BoxBound S α (fun x => q i x v) Q
  field : ∀ᵐ v ∂(chartVol ha).restrict (ringSet a j), BoxBound S α (fun x => w x v) W

namespace Interaction
variable {j : ℕ}

def projection (p : Interaction ha S α j Q W) (x : P) : Ricci5.PeriodMoments.Coeff :=
  fun i => ∫ v in ringSet a j, ⟪p.q i x v,p.w x v⟫ ∂chartVol ha

theorem bound (p : Interaction ha S α j Q W) (hq : 0≤Q) (hw : 0≤W) :
    BoxBound S α p.projection (2*Q*W*volumeFactor*(shellRadius a j)^4) := by
  have h (i) := BoxBound.shell_pairing (finite_shell ha j) hq hw
    (p.qm i) p.wm (p.test i) p.field
  have e : 2*Q*W*(chartVol ha).real (ringSet a j)≤
      2*Q*W*volumeFactor*(shellRadius a j)^4 := by
    rw [mul_assoc (2*Q*W)]
    exact mul_le_mul_of_nonneg_left (volume_shell ha j) (by positivity)
  have v := volumeFactor_pos
  constructor
  · intro x m
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun i => ((h i).size x m).trans e
  · intro x mx y my
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun i => ((h i).diff x mx y my).trans (mul_le_mul_of_nonneg_right e (by positivity))

end Interaction

end ShellTests

end Ricci5.EguchiHanson.Link
