import Ricci5.KummerA1Compose

/-! # Restriction to the fixed axis and differentiation along the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {φ : Position} {D D' : Set Y} {a : ℝ} {F : Scalar} {S T R U V L : ℝ} {k : ℕ}


def axMap (F : Scalar) : Position := fun z => axisPt (F z)

theorem part_axMap (F : Scalar) (i : Ix) :
    part (axMap F) i = fun z => (e 0 i) * F z := by
  ext z
  simp [part,axMap,axisPt,mul_comm]

theorem Reg.axMapSubst (f : Reg D a k F) [OpenD D]
    (h : MapsTo (lift (axMap F)) D D') : Subst D D' a k (axMap F) := by
  refine ⟨h,fun i => ?_⟩
  rw [part_axMap]
  exact f.smul _

theorem axis_subst (S T R : ℝ) (p : Fraction a) (k : ℕ) :
    Subst (cyl S T R) (cyl S T R) a k (axMap (sp 0)) :=
  (sp_reg S T R p k 0).axMapSubst (fun _ j => axis_in j)

theorem Reg.axisTwo (f : Reg (cyl S T R) a 2 F) (p : Fraction a) :
    Reg (cyl S T R) a 2 (F ∘ axis) := f.compTwo p (axis_subst _ _ _ p 2)
theorem Reg.axisThree (f : Reg (cyl S T R) a 3 F) (p : Fraction a) :
    Reg (cyl S T R) a 3 (F ∘ axis) := f.compThree p (axis_subst _ _ _ p 3)

def Axial (D : Set Y) (F : Scalar) := EqOn F (F ∘ axis) D
def TraceEq (D : Set Y) (F G : Scalar) := EqOn (F ∘ axis) (G ∘ axis) D

@[simp] theorem axis_idem (z : Y) : axis (axis z) = axis z := by
  simp [axis,axisPt,e]

@[simp] theorem trace_axial (D : Set Y) (F : Scalar) : Axial D (F ∘ axis) := by
  intro z _; simp

theorem Smooth.axis (f : Smooth (cyl S T R) F) :
    Smooth (cyl S T R) (F ∘ AxisChart.axis) :=
  fun z j => (f _ (axis_in j)).comp z axis_smooth.contDiffAt

theorem trace_pd {z : Y} {i : Dir} (u : i=some 0 ∨ i=none)
    (h : Smooth (cyl S T R) F) (e : z ∈ cyl S T R) :
    pd i (F ∘ axis) z = pd i F (axis z) := by
  apply h.axis.read i e
  simp only [Function.comp_apply,axis_line,u,↓reduceIte]
  exact h.along i (axis_in e)

variable {G : Scalar} {i : Dir}

theorem Axial.tangent (v : Axial (cyl S T R) F) (h : Smooth (cyl S T R) F)
    (u : i=some 0 ∨ i=none) : Axial (cyl S T R) (pd i F) :=
  fun _ e => (pd_congr v i e).trans (trace_pd u h e)

theorem Axial.normal (v : Axial (cyl S T R) F) (h : Smooth (cyl S T R) F)
    {j : Ix} (n : j ≠ 0) : EqOn (X j F) (fun _ => 0) (cyl S T R) := by
  intro z e
  rw [X,pd_congr v _ e]
  apply h.axis.read _ e
  simp [axis_line,n]
  exact hasDerivAt_const _ _

theorem TraceEq.tangent (v : TraceEq (cyl S T R) F G)
    (h : Smooth (cyl S T R) F) (g : Smooth (cyl S T R) G)
    (u : i=some 0 ∨ i=none) : TraceEq (cyl S T R) (pd i F) (pd i G) := by
  intro z e
  simp only [Function.comp_apply,←trace_pd u h e,←trace_pd u g e]
  exact pd_congr v i e

end Ricci5.Kummer.AxisChart
