import Ricci5.KummerReadingEnlarge
import Ricci5.KummerHorizonAnnulus

/-! # Large exterior scales in the actual family of measurements -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Microscope
open Horizon (State packet fieldJet frozen)
open Tracking (Track)
namespace Probe
variable (q : Probe a)
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)}

def focus : Focus a := ⟨q.t,q.x 0,q.valid.time⟩
def current := Microscope.actual q.focus q.shift q.radius
def state (z : Y) := packet AxialFamily.fits (q.current z) q.shift q.radius q.x z

theorem law_eq : OuterPoint.law a q.t q.x = Tracking.law q.state := by
  have h (z : Y) : q.current z = a.path ((OuterPoint.locate a q.t q.x).act z).1
      (Outside.project ((OuterPoint.locate a q.t q.x).act z).2).2 := by
    change a.path _ (Circle.exp (q.x 0 + q.radius*z.2 0)) =
      a.path _ (Circle.exp ((q.x+q.radius • z.2) 0))
    rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; rfl
  have j (z : Y) : OuterPoint.background a q.t q.x z =
      Horizon.fieldAt AxialFamily.fits (q.current z) q.shift q.radius q.x := by
    rw [h]; rfl
  unfold OuterPoint.law
  simp_rw [j]
  rfl

theorem positive : 0 < q.radius := q.valid.admits.pos

theorem large : 32*q.radius ≤ ρ q.x := width _ _
theorem place (m : ‖z.2‖ ≤ 2) : q.radius ≤ ρ (q.x + q.radius • z.2) := by
  have h : ρ q.x / 2 < ρ (q.x + q.radius • z.2) := (q.valid.separate m).1
  linarith [q.positive,q.large]

theorem scale : ρ q.x ≤ (shrink L)⁻¹*q.radius := by
  rw [radius,span,←mul_assoc,inv_mul_cancel₀ (shrink_pos L).ne',one_mul]

theorem delay : |q.shift - q.focus.t| ≤ 1*q.radius^2 := by
  change |start a.T (span L q.x) q.t - q.t| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr q.valid.admits.left),one_mul]
  exact sub_le_iff_le_add'.mpr q.valid.admits.right

structure Large (p : Ultrafilter ℕ) (Q : ∀ i, Probe (B i)) : Prop where
  small : Tendsto (fun i => (B i).l) p (𝓝[>] 0)
  tiny : Tendsto (fun i => (Q i).focus.mass / (Q i).radius^2) p (𝓝 0)

theorem Large.zone (d : Large p Q) (z : Y) :
    Horizon.Zone p 1 L.p.α (fun n => (Q n).radius) (fun n => (Q n).current) z := by
  apply Horizon.of_wide (f:=fun n => (Q n).focus) (σ:=fun n => (Q n).shift)
  refine ⟨Eventually.of_forall fun i => (Q i).positive,d.small,d.tiny,
    ⟨1,Eventually.of_forall fun i => (Q i).delay⟩,?_⟩
  filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with w e
  exact (Q w.1).valid.maps e

end Probe

end Ricci5.Reading
