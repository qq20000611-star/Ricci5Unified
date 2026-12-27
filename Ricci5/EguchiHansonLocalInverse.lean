import Ricci5.EguchiHansonGramDifference

/-! Explicit inverse estimate and difference bound. The common
multiplier mass cancels one of the two inverse factors. -/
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

namespace Data
variable {p q : Data h1} {ε : ℝ}

def Near (p : Data h1) := Close p (reference h1) (1/72)

theorem Near.inverse (h : Near p) : p.gram.det≠0 ∧ ‖p.gram⁻¹‖≤2/mass h1 := by
  apply inverse_near_scalar _ (mass_pos h1) le_rfl
  rw [←reference_gram,norm_sub_rev]
  apply (Close.gram_bound h).trans_eq
  ring

theorem Near.inverse_shell (h : Near p) :
    p.gram.det≠0 ∧ ‖p.gram⁻¹‖≤2/shellMass :=
  ⟨h.inverse.1,h.inverse.2.trans
    (div_le_div_of_nonneg_left (by norm_num) shellMass_pos (mass_lower_bound h1))⟩

theorem Close.inverse_bound (d : Close p q ε) (x : Near p) (y : Near q) :
    ‖p.gram⁻¹-q.gram⁻¹‖≤(144/shellMass)*ε := by
  have m := mass_pos h1
  have e := d.nn
  refine (inverse_difference x.inverse.1 y.inverse.1).trans ?_
  calc
    _ ≤ (2/mass h1)*(36*ε*mass h1)*(2/mass h1) :=
      mul_le_mul (mul_le_mul x.inverse.2 d.gram_bound (norm_nonneg _) (by positivity))
        y.inverse.2 (norm_nonneg _) (by positivity)
    _ = (144/mass h1)*ε := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) shellMass_pos (mass_lower_bound h1)) e

theorem Close.physical_inverse {b R S : ℝ} (d : Close p q ε) (x : Near p) (y : Near q)
    (ha : 0<a) (hb : 0<b) (r : 7*a≤R) (s : 7*b≤S) :
    ‖(p.physical ha R)⁻¹-(q.physical hb S)⁻¹‖≤(144/shellMass)*ε := by
  rw [p.physical_eq ha r,q.physical_eq hb s]
  exact d.inverse_bound x y

end Data

end ShellTests

end Ricci5.EguchiHanson.Link
