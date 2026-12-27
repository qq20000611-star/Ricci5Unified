import Ricci5.KummerOuterPropagate

/-! # Preserving the flat heat equation under coordinate sign changes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

variable (m₀ : Kummer.AxisHeat.Motion)

@[fun_prop] theorem smooth_apply : ContDiff ℝ ∞ m₀.apply := by
  unfold Motion.apply; fun_prop

theorem shifted_pd (p : ContDiff ℝ ∞ F) (i : Dir) :
    pd i (F ∘ m₀.apply) = fun z => m₀.sign i * (pd i F ∘ m₀.apply) z := by
  funext z
  apply pd_eq (p.comp (smooth_apply _))
  have h := (along_pd p i (m₀.apply z)).scomp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_mul (m₀.sign i)) (by simp)
  simpa only [Function.comp_def,m₀.line_map,smul_eq_mul,mul_one] using! h

theorem shifted_second (p : ContDiff ℝ ∞ F) (i : Dir) :
    pd i (pd i (F ∘ m₀.apply)) = (pd i (pd i F)) ∘ m₀.apply := by
  rw [shifted_pd _ p,scale_pd ((smooth_pd p _).comp (smooth_apply _)),shifted_pd _ (smooth_pd p _)]
  simp only [←mul_assoc,m₀.sign_sq,one_mul]

theorem Wave.shift (p : Wave S F) (a : MapsTo m₀.A S S) : Wave S (F ∘ m₀.apply) := by
  refine ⟨p.smooth.comp (smooth_apply _),?_,?_⟩
  · intro v h z
    simp only [Function.comp_def,Motion.apply,map_add,add_right_comm (m₀.A z.2)]
    exact p.period _ (a h) (z.1,m₀.A z.2+m₀.v)
  intro z
  simp only [shifted_second _ p.smooth,shifted_pd _ p.smooth none,Motion.sign,one_mul,Function.comp_apply]
  exact p.heat _

def opposite : Kummer.AxisHeat.Motion :=
  ⟨LinearIsometryEquiv.neg ℝ,0,fun _ => -1,fun _ => by norm_num,fun i => by simp⟩

@[simp] theorem opp_apply (z : Y) : opposite.apply z = (z.1,-z.2) := by
  simp [opposite,Motion.apply]

def Symmetric (s : ℝ) (F : Field) :=
  Transforms inversion s F ∧ ∀ z, F (z.1,-z.2) = F z

def averageFlip (s : ℝ) (m₀ : Kummer.AxisHeat.Motion) (F : Field) (z : Y) :=
  (1/2) * (F z + s*F (m₀.apply z))

theorem Wave.flip (q : Wave S F) (a : MapsTo m₀.A S S) (s : ℝ) :
    Wave S (averageFlip s m₀ F) := (q.add ((q.shift _ a).scale s)).scale _

end Ricci5.Outer
