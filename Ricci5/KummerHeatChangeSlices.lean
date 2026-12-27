import Ricci5.KummerHeatChangeInverse

/-! # Recovering twice differentiable spatial slices after a change of coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

def sectionAt (R : Set Y) (t : ℝ) : Set E := {x | (t,x) ∈ R}

theorem fibre_open (o : Interior T α R) (t : ℝ) : IsOpen (sectionAt R t) :=
  o.openSet.preimage (continuous_const.prodMk continuous_id)

theorem spatial_one (o : Interior T α R) (h : low T α R F) (t : ℝ) :
    ContDiffOn ℝ 1 (slice F t) (sectionAt R t) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen (fibre_open o t)]
  refine ⟨fun x u => DifferentiableAt.differentiableWithinAt
    ((h (t,x) u).near.self_of_nhdsWithin (o.slabSet u)),by simp,contDiffOn_zero.mpr ?_⟩
  intro x u
  exact ((full_cont (h (t,x) u) o.frac (slab_mem o u)).comp
    (f:=fun y => (t,y)) (x:=x) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem spatial_two (o : Interior T α R) (h : low T α R F)
    (b : ∀ i, low T α R (ds i F)) (e : z ∈ R) :
    ContDiffAt ℝ 2 (slice F z.1) z.2 := by
  have d := fibre_open o z.1
  refine ContDiffOn.contDiffAt (s:=sectionAt R z.1) ?_ (d.mem_nhds e)
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen d]
  refine ⟨(spatial_one o h z.1).differentiableOn one_ne_zero,by simp,?_⟩
  have c : ContDiffOn ℝ 1
      (fun x => ∑ i, ds i F (z.1,x) • EuclideanSpace.proj i) (sectionAt R z.1) :=
    ContDiffOn.sum fun i _ => (spatial_one o (b i) z.1).smul
      (contDiffOn_const (c:=(EuclideanSpace.proj i : E →L[ℝ] ℝ)))
  exact c.congr fun x _ => full_eq F (z.1,x)

namespace Sheet
variable (r : Sheet T α φ ψ D R)
include r

theorem comp_c1 (h : high T α D F) :
    ContDiffOn ℝ 1 (F ∘ moveTo ψ) R :=
  (c₁ r.source h).comp r.inverse r.backward

theorem comp_ds (h : high T α D F) (i : Ix) : low T α R (ds i (F ∘ moveTo ψ)) :=
  fun y e => (r.comp_low (r.ds_low h i) y e).congr
    ((r.push _ e).filter_mono nhdsWithin_le_nhds)

theorem comp_smooth (h : high T α D F) (e : y ∈ R) : Smooth T (F ∘ moveTo ψ) y := by
  have a := ((r.comp_c1 h).contDiffAt (r.target.openSet.mem_nhds e)).differentiableAt one_ne_zero
  exact ⟨spatial_two r.target (r.comp_low (fun z u => (h z u).value)) (r.comp_ds h) e,
    (a.comp y.1 (f:=fun t => (t,y.2)) (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt⟩

end Sheet

end Ricci5.HeatChange
