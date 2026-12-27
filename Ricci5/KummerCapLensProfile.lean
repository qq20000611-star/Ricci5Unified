import Ricci5.KummerCapLensBolt

/-! # Smooth inner profiles at arbitrary translated and scaled centers -/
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

def metric (R : ℝ) (m : Spin × C2) (x : E) :=
  stack (Mark.affine m.1 (m.2 + R • lateral x))

theorem regular (h : Mark.Band o) (R : ℝ) (p : C2) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry (metric R)) ((o,p),x) := by
  apply contDiffAt_pi.mpr
  intro j
  apply BaseMetric.stack_smooth (F:=fun z : (Spin × C2) × E =>
    Mark.affine z.1.1 (z.1.2 + R • lateral z.2))
  exact Mark.affine_smooth (f:=fun z : (Spin × C2) × E => z.1.1)
    (A:=fun z => z.1.2 + R • lateral z.2) h (by fun_prop)
    (by unfold lateral; fun_prop)

theorem definite (h : Mark.Band o) (R : ℝ) (p : C2) (x : E) :
    (ProductAtlas.sq (metric R (o,p) x)).PosDef :=
  BaseMetric.definite_iff.mp
    (BaseMetric.stack_pos (Mark.affine_symm _ _) (h.affine_positive _))

def draw (r R s t : ℝ) (p : C2) (b : Tip) (d : Bool) (U : Tensor) :=
  inspectAll 1 s (R*r) (center r p t) (carry r b d U)

theorem display (f : Collar.Fits S) (e : 0 < r) (h : Mark.Band o)
    (k : r^2 * radiusSq (p + R • lateral x) ≤ S)
    (g : r * radiusSq (p + R • lateral x) < 64 * Mark.scale o)
    (b : Tip) (d : Bool) (s t u : ℝ) :
    live (draw r R s t p b d (Frozen.model f (r^2 • o))) (u,x) =
      metric R (o,p) x := by
  rw [draw,Lens.live_all,one_smul]
  change live (carry _ _ _ _) (s+(R*r)^2*u,center r p t+(R*r) • x) = _
  rw [carry_at,change,location e]
  have a := h.rescale (sq_pos_of_pos e)
  have m := mul_lt_mul_of_pos_left g e
  rw [raw f a]
  · simp only [lateral,flat.symm_apply_apply]
    exact pull_affine e h _
  · simp only [lateral,flat.symm_apply_apply,dilate_radius]; exact k
  simp only [lateral,flat.symm_apply_apply,dilate_radius,Mark.scale_rescale _ e]
  unfold lateral at m
  linarith only [m]

end Ricci5.CapLens
