import Ricci5.EguchiHansonModelInsertion
import Ricci5.EguchiHansonCutModePairing

/-! A projection equation derived on an Eguchi--Hanson slice from
the material equation and the constrained integrals. The actual
transverse operator acts in the metric Hilbert space. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
open Ricci5.PeriodMoments.QuaternionFrame
variable {a R b : ℝ}
namespace ShellTests

open Ricci5.PeriodMoments Ricci5.PeriodMoments.Material
open Ricci5.CapMoments
variable {I J : Ricci5.PeriodMoments.Material.Interval} {h1 : (0:ℝ)<1}
  {v : Ricci5.PeriodMoments.Coeff} {c : ℝ}

/-- Here the tests have the radial model values at the observation.
Their time and axial derivatives are retained, and may be nonzero. -/
theorem model_multiplier (ha : 0<a) (h1 : (0:ℝ)<1) (sep : 7*a≤R)
    (q : Fin 3 → Patch Columns (chartVol ha) I J)
    (w : Patch Columns (chartVol ha) I J) (f Lw : Fibre ha) {F}
    (pde : w.heat c=Lw+f+synthesize (insertion ha h1) v)
    (kernel : FibreGraph w.value Lw F)
    (val : ∀ i, (q i).value=density ha R i)
    (con : ∀ i, (q i).ZeroMoment w) (i : Fin 3) :
    v i= -(⟪density ha R i,f⟫+
      (⟪(q i).heat c,w.value⟫-2*c*⟪(q i).dz 0,w.dz 0⟫)+
      ⟪density ha R i,Lw⟫)/mass h1 ∧
    ∃ hR : 0<R, ⟪density ha R i,Lw⟫=⟪defect ha hR i,w.value⟫ := by
  have hr : 0<R := by linarith
  have e := adjoint ha hr kernel i
  refine ⟨?_,hr,e⟩
  have h := (con i).heat_identity (q i) w c
  rw [val,pde,inner_add_right,inner_add_right,real_inner_smul_left] at h
  have k := congrFun (project_insertion ha h1 sep v) i
  rw [testMap_apply,Pi.smul_apply,smul_eq_mul] at k
  rw [k] at h
  apply (eq_div_iff (mass_pos h1).ne').mpr
  linarith only [h]

/-- The transverse term in the previous equality is small uniformly
in the cap parameter if the solution is controlled on the cutoff annulus. -/
theorem transverse_bound {P : Type*} [PseudoMetricSpace P] (S : Set P) (α W : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ {a R : ℝ} (ha : 0<a) (_ : 0<R)
      (w Lw : P → Fibre ha) (v : P → OpenChart → Columns),
      0≤W → (∀ x∈S, ∃ F, FibreGraph (w x) (Lw x) F) →
      (∀ x∈S, v x=ᵐ[chartVol ha] w x) →
      (∀ᵐ y ∂(chartVol ha).restrict (edgeSet a R), BoxBound S α (fun x => v x y) W) →
      BoxBound S α (fun x => testMap (density ha R) (Lw x)) (K*W/R^2) := by
  obtain ⟨K,k,u⟩ := edge_holder (S:=S) (α:=α) (W:=W)
  refine ⟨K,k,?_⟩
  intro a R ha hR w Lw v hw g r b
  have d (x) (hx : x∈S) : testMap (density ha R) (Lw x)=testMap (defect ha hR) (w x) := by
    obtain ⟨F,t⟩ := g x hx
    exact funext (adjoint ha hR t)
  have h := u ha hR w v hw r b
  exact ⟨fun x hx => by rw [d x hx]; exact h.size x hx,
    fun x hx y hy => by rw [d x hx,d y hy]; exact h.diff x hx y hy⟩

end ShellTests

end Ricci5.EguchiHanson.Link
