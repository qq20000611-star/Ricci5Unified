import Ricci5.KummerAtlasHeatSpace

/-! # The actual spatial and one-sided time derivatives of the parametrix -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def dx (i : Ix) (f : E → ℝ) (x : E) := fderiv ℝ f x (e i)

theorem slice_ds (i : Ix) (F : Field) (t : ℝ) : slice (ds i F) t = dx i (slice F t) := rfl

namespace Tower

variable (k : Fraction α) (h : Par T V 2 α M) (n : 0 ≤ M)
include k h n

theorem smooth (a : z ∈ slab T) : Smooth T (V []) z :=
  ⟨(twice k h n a).contDiffAt,(h.jets.time [] (by decide) _ _ a).differentiableWithinAt⟩

theorem space (i : Ix) (q : degree w ≤ 1) (a : t ∈ Icc 0 T) :
    slice (ds i (V w)) t = slice (V (some i::w)) t := by
  funext x
  rw [slice_ds,dx,der k h n a q,grad_e]
  rfl

theorem ds_eq (i : Ix) (q : degree w ≤ 1) (a : z ∈ slab T) :
    ds i (V w) z = V (some i::w) z := congrFun (space k h n i q a) z.2

theorem two_eq (i j : Ix) (a : z ∈ slab T) :
    ds i (ds j (V [])) z = V [some i,some j] z := by
  change dx i (slice (ds j (V [])) z.1) _ = _
  rw [space k h n j (by decide) a]
  exact ds_eq k h n i (by simp [cost]) a

omit k n in
theorem rate_eq (p : 0 < T) (a : z ∈ slab T) : rate T (V []) z = V dt z :=
  (h.jets.time [] (by decide) _ _ a).derivWithin (uniqueDiffOn_Icc p _ a)

theorem heat_eq (p : 0 < T) (a : z ∈ slab T) :
    rate T (V []) z - ∑ i, ds i (ds i (V [])) z = P V z := by
  simp only [P,second,two_eq k h n _ _ a,rate_eq h p a]

end Tower

variable {f g : E → ℝ}

theorem dx_congr (h : f =ᶠ[𝓝 x] g) (i : Ix) : dx i f x = dx i g x := by rw [dx,h.fderiv_eq,dx]

theorem dx_add (q : DifferentiableAt ℝ f x) (r : DifferentiableAt ℝ g x) (i : Ix) :
    dx i (f+g) x = dx i f x + dx i g x := by
  rw [dx,fderiv_add q r]; rfl

theorem dx_mul (q : DifferentiableAt ℝ f x) (r : DifferentiableAt ℝ g x) (i : Ix) :
    dx i (f*g) x = dx i f x * g x + f x * dx i g x := by
  simp only [dx,fderiv_mul q r,add_apply,smul_apply,
    smul_eq_mul]
  ring

theorem dx_diff (q : ContDiffAt ℝ 2 f x) (i : Ix) :
    DifferentiableAt ℝ (dx i f) x :=
  ((q.fderiv_right (m:=1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero

end Ricci5.AtlasHeat
