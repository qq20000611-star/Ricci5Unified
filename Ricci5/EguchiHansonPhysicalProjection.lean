import Ricci5.EguchiHansonPhysicalGram

/-! Actual constraint elimination for each sufficiently far member of
the rescaled sequence. The three coefficients are unique. -/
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
open Ricci5.CapMoments

open Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
variable {h1 : (0:ℝ)<1}

namespace PhysicalTests

theorem test_mem (p : PhysicalTests h1) (n i) : MemLp (p.test n i) 2 (chartVol h1) := by
  refine (inverse_four_mem h1 (mul_nonneg p.density_const p.mode_const)).of_le (p.measurable n i) ?_
  filter_upwards [p.test_bound n i] with x h
  exact h.trans (le_abs_self _)

theorem insert_mem (p : PhysicalTests h1) (n i) : MemLp (p.insert n i) 2 (chartVol h1) := by
  refine (inverse_four_mem h1 p.mode_const).of_le (p.insert_meas n i) ?_
  filter_upwards [p.insert_bound n i] with x h
  exact h.trans (le_abs_self _)

def testClass (p : PhysicalTests h1) (n : ℕ) (i : Fin 3) : Fibre h1 := (p.test_mem n i).toLp _
def multiplier (p : PhysicalTests h1) (n : ℕ) (i : Fin 3) : Fibre h1 := (p.insert_mem n i).toLp _

theorem gram_pairing (p : PhysicalTests h1) (n) :
    pairingMatrix (p.testClass n) (p.multiplier n)=p.gram n := by
  rw [p.gram_eq n]
  funext i j
  change ⟪p.testClass n i,p.multiplier n j⟫=_
  rw [L2.inner_def]
  apply integral_congr_ae
  have h : (p.testClass n i : OpenChart → Columns)=ᵐ[chartVol h1]p.test n i :=
    (p.test_mem n i).coeFn_toLp
  have m : (p.multiplier n j : OpenChart → Columns)=ᵐ[chartVol h1]p.insert n j :=
    (p.insert_mem n j).coeFn_toLp
  filter_upwards [h,m] with x u v
  simp only [u,v]

theorem test_physical (p : PhysicalTests h1) (n) (f : Fibre h1) (i) :
    testMap (p.testClass n) f i =
      physicalMoment (p.radius n) (p.R n) (p.J n) (p.Z n i) f := by
  rw [testMap_integral]
  have e := scaled_pairing (p.radius n) h1 (p.R n) 1 (p.J n) (p.Z n i) f
  simp only [one_mul,one_smul] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  have h : (p.testClass n i : OpenChart → Columns)=ᵐ[chartVol h1]p.test n i :=
    (p.test_mem n i).coeFn_toLp
  filter_upwards [h] with x u
  simp only [u,test]

def constraint (p : PhysicalTests h1) (n : ℕ) (f : Fibre h1) (i : Fin 3) :=
  physicalMoment (p.radius n) (p.R n) (p.J n) (p.Z n i) f

theorem correct (p : PhysicalTests h1) :
    ∀ᶠ n in atTop, ∀ f : Fibre h1,
      ∃ coeffs : Ricci5.PeriodMoments.Coeff,
        p.constraint n (f+synthesize (p.multiplier n) coeffs)=0 ∧
        ‖coeffs‖ ≤ (2/shellMass)*‖p.constraint n f‖ ∧
        ∀ v, p.constraint n (f+synthesize (p.multiplier n) v)=0 → v=coeffs := by
  filter_upwards [p.gram_inverse] with n h
  have eq : p.constraint n=(testMap (p.testClass n) : Fibre h1 → Ricci5.PeriodMoments.Coeff) :=
    funext fun f => funext fun i => (p.test_physical n f i).symm
  rw [eq]
  rw [←p.gram_pairing] at h
  intro f
  exact ⟨_,test_projected h.1 f,(multipliers_norm _ _).trans
    (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)),fun _ e => multipliers_unique h.1 f e⟩

end PhysicalTests

end Ricci5.EguchiHanson.Link
