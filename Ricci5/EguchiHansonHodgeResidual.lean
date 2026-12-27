import Ricci5.EguchiHansonRadialTransfer
import Ricci5.EguchiHansonThreeModes
import Ricci5.EguchiHansonStationaryTest

/-! The full three-form d(ds ∧ u + β) in a regular Euler frame.
At this stage no component of the closedness equation is assumed. -/
noncomputable section
open Set MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open PeriodForm

def ds (b : Family) (i : Fin 3) (x : ℝ × Angle) :=
  deriv (fun t => b t i x.2) x.1

def defect (u b : Family) (i : Fin 3) (x : ℝ × Angle) :=
  ds b i x-exterior (u x.1) i x.2

def tangentialD (b : Family) (x : ℝ × Angle) :=
  dx (b x.1 0) x.2+dy (b x.1 1) x.2+dz (b x.1 2) x.2

structure StripJets (u b : Family) : Prop where
  smooth : ∀ s∈unitSegment, Regular (u s)
  joint : Joint u
  tangent : Joint b
  x : Joint (fun s i => dx (u s i))
  y : Joint (fun s i => dy (u s i))
  z : Joint (fun s i => dz (u s i))
  diff : ∀ i, ∀ x∈middle, DifferentiableAt ℝ (fun t => b t i x.2) x.1
  radialCont : ∀ i, ContinuousOn (ds b i) middle

variable {a : ℝ} {u b : Family}

/-- The first component is purely angular. The minus sign on the
second component follows the same orientation as quaternionForm. -/
def hodgeD (a : ℝ) (u b : Family) (y : EulerShell) : ℍ :=
  let x := pull a y
  let w := fun i => Real.sqrt (weights a (point a x.1 x.2) i)
  let A := speed a x.1*w 0
  let e := fun i => defect u b i x
  ⟨tangentialD b x/(w 1*w 2*w 3), -(e 0/(A*w 2*w 3)), e 1/(A*w 3*w 1),
    (e 2+Real.cos x.2.1*e 1)/(A*w 1*w 2)⟩

theorem defect_zero {y : EulerShell} (ha : 0<a) (hy : y∈regularBox a)
    (zero : hodgeD a u b y=0) (i) : defect u b i (pull a y)=0 := by
  let x := pull a y
  have hx : x∈inside := pull_inside ha hy
  have hs : x.1∈Ioo (0:ℝ) 1 := hx.1
  have ps := hs.1
  have d : 0<1-x.1^2 := by nlinarith [hs.2]
  have hv : 0<speed a x.1 := by unfold speed; positivity
  let w := fun i => Real.sqrt (weights a (point a x.1 x.2) i)
  have pr : ∀ i, 0<w i := by
    have r := radial_gt ha hs
    have rp := ha.trans r
    have f := profile_pos ha r
    have t := Real.sin_pos_of_mem_Ioo hx.2.1
    intro k
    fin_cases k <;> simp [w,point,weights,angular] <;> positivity
  have nz (j k : Fin 4) : speed a x.1*w 0*w j*w k≠0 :=
    (mul_pos (mul_pos (mul_pos hv (pr 0)) (pr j)) (pr k)).ne'
  have e₀ : -(defect u b 0 x/(speed a x.1*w 0*w 2*w 3))=0 := congrArg (fun z : ℍ => z.imI) zero
  have e₁ : defect u b 1 x/(speed a x.1*w 0*w 3*w 1)=0 := congrArg (fun z : ℍ => z.imJ) zero
  have e₂ : (defect u b 2 x+Real.cos x.2.1*defect u b 1 x)/(speed a x.1*w 0*w 1*w 2)=0 :=
    congrArg (fun z : ℍ => z.imK) zero
  rw [neg_eq_zero,div_eq_zero_iff] at e₀
  rw [div_eq_zero_iff] at e₁ e₂
  have m := e₁.resolve_right (nz _ _)
  fin_cases i
  · exact e₀.resolve_right (nz _ _)
  · exact m
  · simpa only [m,mul_zero,add_zero] using! (e₂.resolve_right (nz _ _))

theorem StripJets.toCylinder (h : StripJets u b) (ha : 0<a)
    (zero : ∀ᵐ y ∂metricEndVolume a a, hodgeD a u b y=0) : Cylinder u b := by
  refine ⟨h.smooth,h.joint,h.tangent,h.x,h.y,h.z,?_⟩
  have ce : Joint (fun s => exterior (u s)) := by
    intro i
    fin_cases i
    · exact (h.y 2).sub (h.z 1)
    · exact (h.z 0).sub (h.x 2)
    · exact (h.x 1).sub (h.y 0)
  intro i y hy s hs
  have c : ContinuousOn (defect u b i) middle :=
    (h.radialCont i).sub ((ce i).mono (fun _ m => ⟨Ioo_subset_Icc_self m.1,m.2⟩))
  have eq := closed_transfer ha c (zero.mono (fun _ hz m => defect_zero ha m hz i))
  have m : (s,y)∈middle := ⟨hs,hy⟩
  have d : ds b i (s,y)=exterior (u s) i y := sub_eq_zero.mp (eq m)
  rw [←d]
  exact (h.diff i _ m).hasDerivAt

end Ricci5.EguchiHanson.Link
