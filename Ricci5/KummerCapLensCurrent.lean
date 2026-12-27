import Ricci5.KummerCapLensGerm
import Ricci5.KummerTrackingProfile
import Ricci5.KummerMicroscopePhase

/-! # The actual axial variable in a moving core window -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

open BaseMetric (stack value_stack)
open CapScale (dilate dilate_radius)
open ALE (Spin)
variable {o : Spin} {R S : ℝ}

open Microscope
open Horizon (State)
open Tracking (Track)
namespace Core
variable (a : Core i)
variable {I : Type*} {l : Filter I} {A : I → Stage L} {Q : ∀ n, Core (A n)}

def focus : Focus i := ⟨a.t,a.u,a.time⟩
def normalized (z : Y) := (a.mass^2)⁻¹ • a.current z
def coeffs (z : Y) := data (a.background z) z

theorem law_eq : a.law = Tracking.law a.coeffs := rfl

theorem axis (z : Y) :
    (a.atPoint z).2 = Circle.exp (Microscope.angle a.u a.radius z) := by
  change Circle.exp (height (frame a.mass (center a.mass a.p a.u+
    (shrink L*a.mass) • z.2))) = _
  rw [location a.positive]
  simp only [height,flat.symm_apply_apply]
  rfl

theorem normalized_eq (z : Y) :
    a.normalized z = phase a.focus a.shift a.radius z := by
  rw [normalized,current,a.axis]; rfl

theorem window (m : Tendsto (fun n => (A n).l) l (𝓝[>] 0)) (Q : ∀ n, Core (A n)) (z : Y) :
    Grid l (fun n => (Q n).focus) (fun n => (Q n).shift) (fun n => (Q n).radius) 1 z := by
  refine ⟨Eventually.of_forall fun n => (Q n).admits.pos,?_,⟨1,?_⟩,?_⟩
  · have h := (Grid.inner (fun n => (Q n).focus) m).const_mul (shrink L)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun n => (mul_div_assoc _ _ _).symm)
  · filter_upwards with n
    change |(Q n).shift-(Q n).t| ≤ _
    rw [shift,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Q n).admits.left),one_mul]
    exact sub_le_iff_le_add'.mpr (Q n).admits.right
  filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with w e
  exact (Q w.1).maps e

end Core

end Ricci5.CapLens
