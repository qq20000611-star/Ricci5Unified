import Ricci5.KummerB3Axial
import Ricci5.KummerB3Reparam

/-! # General negative test classes, including the zero class -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {m : Marking μ H ι κ} {q : PeriodPath m}
/-- The coordinates λ of b in a fixed negative orthonormal basis.
By linearity in b the component is Q(b,p_i). -/
def component (i : ι) (β : κ → ℝ) (p : Matrix ι κ ℝ) := ∑ j, β j * p i j

def scalar (i : ι) (β : κ → ℝ) (p : Axial → Matrix ι κ ℝ) (z : Axial) :=
  component i β (p z)

def velocity (p : Axial → Matrix ι κ ℝ) (z : Axial) : Matrix ι κ ℝ :=
  .of fun i j => spaceD (fun y => p y i j) z

def PeriodPath.coord (q : PeriodPath m) (i : ι) (β : κ → ℝ) (r : ℝ) :=
  component i β (q.u r)

theorem PeriodPath.rate_coord (q : PeriodPath m) (i : ι) (β : κ → ℝ) :
    HasDerivAt (q.coord i β) (component i β (m.variation (q.U 0))) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (q.differential i j).const_mul (β j)

theorem PeriodPath.regular (q : PeriodPath m) :
    ∀ᶠ s in 𝓝 0, ∀ i j, DifferentiableAt ℝ (fun r => q.u r i j) s := by
  have c := q.dG.self_of_nhds.continuousAt.sub (continuousAt_const (y := (1 : End H)))
  have r : ∀ᶠ s in 𝓝 0, ‖q.G s-1‖ < 1/2 :=
    c.norm (gt_mem_nhds (show ‖q.G 0-1‖ < 1/2 by rw [q.center,sub_self,norm_zero]; norm_num))
  have el : ∀ᶠ s in 𝓝 0, Elliptic (q.G s) := r.mono fun _ a => elliptic_near a
  filter_upwards [eventually_eventually_nhds.mpr q.period,eventually_eventually_nhds.mpr el,q.dG]
    with s hs e ds
  exact fun i j => (Germ.differential (A := q.P) (B := q.N) (u := q.u)
    hs e ds.hasDerivAt i j).differentiableAt

theorem PeriodPath.rate_near (q : PeriodPath m) (i : ι) (β : κ → ℝ) :
    deriv (q.coord i β) =ᶠ[𝓝 0] fun r => ∑ j, β j * deriv (fun s => q.u s i j) r := by
  filter_upwards [q.regular] with s h
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (h i j).hasDerivAt.const_mul (β j)).deriv

section
variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] [CompleteSpace H]

theorem AxialJet.coord (a : AxialJet q) (i : ι) (β : κ → ℝ) :
    HasDerivAt (deriv (q.coord i β))
      (component i β (correction m.p (m.variation (q.U 0))) +
        component i β (m.variation q.second)) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (a.acceleration i j).const_mul (β j)
  apply (h.congr_of_eventuallyEq (q.rate_near i β)).congr_deriv
  simp only [component,mul_add,Finset.sum_add_distrib]

end

variable {z : Axial} {p : Axial → Matrix ι κ ℝ}

def AlongZ (q : PeriodPath m) (p : Axial → Matrix ι κ ℝ) (z : Axial) :=
  q.u =ᶠ[𝓝 0] fun r => p (r+z.1,z.2)

def AlongT (q : PeriodPath m) (p : Axial → Matrix ι κ ℝ) (z : Axial) :=
  q.u =ᶠ[𝓝 0] fun r => p (z.1,r+z.2)

theorem AlongZ.graph (e : AlongZ q p z) : p z = m.p := by
  have h := (show q.u =ᶠ[𝓝 0] fun r => p (r+z.1,z.2) from e).self_of_nhds
  simpa only [zero_add,Prod.mk.eta,q.graph] using h.symm

theorem AlongZ.rate (e : AlongZ q p z) : velocity p z = m.variation (q.U 0) := by
  ext i j
  have eq : (fun r => q.u r i j) =ᶠ[𝓝 0] fun r => p (r+z.1,z.2) i j :=
    e.mono fun _ h => congrArg (fun A : Matrix ι κ ℝ => A i j) h
  have h := eq.deriv_eq.symm.trans (q.differential i j).deriv
  rw [deriv_comp_add_const (fun r => p (r,z.2) i j) z.1 0,zero_add] at h
  exact h

theorem AlongT.rate (e : AlongT q p z) (i : ι) (β : κ → ℝ) :
    timeD (scalar i β p) z = component i β (m.variation (q.U 0)) := by
  have eq : q.coord i β =ᶠ[𝓝 0] fun r => scalar i β p (z.1,r+z.2) :=
    e.mono fun _ h => by rw [PeriodPath.coord,h]; rfl
  have h := eq.deriv_eq.symm.trans (q.rate_coord i β).deriv
  rw [deriv_comp_add_const (fun r => scalar i β p (z.1,r)) z.2 0,zero_add] at h
  exact h

theorem AlongZ.scalar_rate (e : AlongZ q p z) (i : ι) (β : κ → ℝ) :
    spaceD (scalar i β p) z = component i β (m.variation (q.U 0)) := by
  have eq : q.coord i β =ᶠ[𝓝 0] fun r => scalar i β p (r+z.1,z.2) :=
    e.mono fun _ h => by rw [PeriodPath.coord,h]; rfl
  have h := eq.deriv_eq.symm.trans (q.rate_coord i β).deriv
  rw [deriv_comp_add_const (fun r => scalar i β p (r,z.2)) z.1 0,zero_add] at h
  exact h

variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] [CompleteSpace H]

theorem AlongZ.scalar_acceleration (e : AlongZ q p z) (a : AxialJet q) (i : ι) (β : κ → ℝ) :
    spaceDD (scalar i β p) z = component i β (correction (p z) (velocity p z)) +
      component i β (m.variation q.second) := by
  have eq : q.coord i β =ᶠ[𝓝 0] fun r => scalar i β p (r+z.1,z.2) :=
    e.mono fun _ h => by rw [PeriodPath.coord,h]; rfl
  have k : deriv (q.coord i β) =ᶠ[𝓝 0] fun r => spaceD (scalar i β p) (r+z.1,z.2) :=
    eq.deriv.trans (.of_forall (fun r =>
      deriv_comp_add_const (fun s => scalar i β p (s,z.2)) z.1 r))
  have h := k.deriv_eq.symm.trans (a.coord i β).deriv
  rw [deriv_comp_add_const (fun r => spaceD (scalar i β p) (r,z.2)) z.1 0,zero_add] at h
  rw [e.graph,e.rate]
  exact h

end Ricci5.Kummer.Projection.Tensor
