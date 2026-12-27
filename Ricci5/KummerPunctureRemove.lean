import Ricci5.KummerPunctureLimit
import Ricci5.KummerPunctureDerives

/-! # Canonical measurable extensions across the missing axis and final face -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

def domain (T : ℝ) := {y : Y | y.1 < T ∧ 0 < radius 0 y}

theorem opened (T : ℝ) : IsOpen (domain T) :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const (radius_cont _))

def cut (T : ℝ) (F : Field) := (domain T).indicator F

theorem cut_eq (h : z ∈ domain T) : cut T F =ᶠ[𝓝 z] F := by
  filter_upwards [(opened T).mem_nhds h] with y u using indicator_of_mem u _

theorem cut_measurable (h : ∀ y ∈ domain T, ContinuousAt F y) : Measurable (cut T F) := by
  classical
  have g : ContinuousOn F (domain T) := fun y m => (h y m).continuousWithinAt
  rw [show cut T F = (domain T).piecewise F 0 by
    funext x; by_cases d : x ∈ domain T <;> simp [cut,d]]
  exact g.measurable_piecewise continuousOn_const (opened T).measurableSet

theorem cut_order (h : ∀ y ∈ domain T, ContinuousAt F y) (q : 0 ≤ M) (u : m ≤ 3)
    (b : ∀ y ∈ domain T, |F y| ≤ M * size y ^ n * (radius 0 y ^ m)⁻¹) :
    Outer.Order (cut T F) := by
  refine ⟨n,m,_,cut_measurable h,q,u,fun y v => ?_⟩
  by_cases c : y ∈ domain T
  · rw [(cut_eq c).eq_of_nhds]
    exact b y c
  rw [cut,indicator_of_notMem c,abs_zero]
  have e := size_pos y
  positivity

theorem cut_zero (t : y.1 < T) (v : 0 < radius 0 y) :
    cut T F y = F y := indicator_of_mem (show y ∈ domain T from ⟨t,v⟩) _

theorem cut_derive {i : Dir} (h : ∀ y ∈ domain T, HasLineDerivAt ℝ F (G y) y (dir i)) :
    Derives T i (cut T F) (cut T G) := by
  intro y t v
  rw [cut_zero t v]
  exact (h _ ⟨t,v⟩).congr_of_eventuallyEq (cut_eq ⟨t,v⟩)

end Ricci5.Puncture
