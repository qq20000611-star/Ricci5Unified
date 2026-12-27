import Ricci5.KummerCapLensCurrent

/-! # Identification of the limiting coefficients at every point of the rescaled chart -/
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

structure Along (l : Filter I) (Q : ∀ n, Core (A n)) (o : Spin) (p : C2) : Prop where
  small : Tendsto (fun n => (A n).l) l (𝓝[>] 0)
  central : Tendsto (fun n => (Q n).focus.face) l (𝓝 o)
  plane : Tendsto (fun n => (Q n).p) l (𝓝 p)
  band : Mark.Band o

theorem norm_state (k : a.mass^2*radiusSq (a.p+shrink L • lateral z.2) < patch)
    (g : a.mass*radiusSq (a.p+shrink L • lateral z.2) < 64 * Mark.scale (a.normalized z)) :
    a.coeffs z = Horizon.pair (metric (shrink L) (a.normalized z,a.p)) z.2 :=
  scaled AxialFamily.fits a.positive (a.current_band z) k g a.b a.d a.shift a.u z.1

variable (h : Along l Q o p)
include h

theorem Along.collapse : Tendsto (fun n => (Q n).mass) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => (Q n).positive.le) _
    (Grid.inner (fun n => (Q n).focus) h.small)
  filter_upwards with n
  exact le_div_self (Q n).positive.le (Q n).focus.long (by linarith [(Q n).focus.short])

theorem Along.mark (z : Y) :
    Track l 1 L.p.α (fun n => (Q n).normalized) z o :=
  ((window h.small Q z).track h.central).congr
    (Eventually.of_forall fun v => ((Q v.1).normalized_eq v.2).symm) rfl

theorem Along.germ (z : Y) :
    ∀ᶠ y in joint l 1 z, (Q y.1).coeffs y.2 =
      Horizon.pair (metric (shrink L) ((Q y.1).normalized y.2,(Q y.1).p)) y.2.2 := by
  have b : Tendsto (fun y : I × Y => radiusSq ((Q y.1).p + shrink L • lateral y.2.2))
      (joint l 1 z) (𝓝 (radiusSq (p+shrink L • lateral z.2))) := by
    let f (v : C2 × E) := radiusSq (v.1+shrink L • lateral v.2)
    have c : Continuous f := radiusSq_continuous.comp (by unfold lateral; fun_prop)
    exact c.continuousAt.tendsto.comp
      ((h.plane.comp joint_fst).prodMk_nhds (Tracking.space l 1 z L.p.holder).limit)
  have u := h.collapse.comp (joint_fst (T:=1) (z:=z))
  have v := (h.band.smooth.continuousAt.tendsto.comp (h.mark z).limit).const_mul 64
  have a := (u.pow 2).mul b
  have d := u.mul b
  rw [zero_mul] at d
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_mul] at a
  filter_upwards [a.eventually (gt_mem_nhds AxialFamily.fits.pos),
    d.eventually_lt v (mul_pos (by norm_num) h.band.scale_pos)] with y m n
  exact (Q y.1).norm_state m n

end Core

end Ricci5.CapLens
