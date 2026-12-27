import Ricci5.KummerMainDefect
import Ricci5.KummerMainInverse

/-! # A continuous terminal update in the physical coordinate -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

variable {B F : Fn} {E : Jet} {l d f A : ℝ}

/-- Freeze the drift and the previous field in the lower order terms.
At a fixed point this is precisely the physical drift equation. -/
def rhs (p : Params) (z l : ℝ) (U V E : Jet) (B F : Fn) : Fn :=
  F + B * E .z + l^2 • remainder p z B U V

def inputCost (d f A M : ℝ) := f + 8*d*A + 33*d*M

theorem rhs_bound (m : ModelBound p hz U V M) (a : Speed p B d)
    (h : Readings p (.pair z hz) p.k E (A*l^2))
    (j : ForcingBound p (.pair z hz) F (f*l^2)) :
    ForcingBound p (.pair z hz) (rhs p z l U V E B F) (inputCost d f A M*l^2) := by
  refine ((j.add (advect a h)).add ((residual a m).mul (l^2))).mono (le_of_eq ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  unfold inputCost
  ring

variable (g : Datum p (.pair z hz) (rhs p z l U V E B F))

def step (g : Datum p (.pair z hz) (rhs p z l U V E B F)) : Jet :=
  Terminal.clip p ((l^2*B (p.T,z)) • V) + (J p (.pair z hz) g.pack).raw

theorem step_off (i : Slot) : outside p (step g i) := by
  intro u h
  rw [step,Pi.add_apply,Pi.add_apply,(J p _ g.pack).off i u h,add_zero]
  exact cut_out _ _ _ h

theorem step_eq (m : ModelBound p hz U V M) {x : Point} (hx : x ∈ p.strip) :
    heat p (l^2 • U + step g) x = F x + B x * (l^2 • U + E) .z x := by
  rw [heat_add,heat_smul,m.caloric,smul_zero,zero_add,step,heat_add,Pi.add_apply,
    (J_solves g.pack).pde hx,← g.read hx]
  have r : heat p (Terminal.clip p ((l^2*B (p.T,z)) • V)) x =
      heat p ((l^2*B (p.T,z)) • V) x := by
    unfold heat
    rw [←clip_eq _ _ .t hx,←clip_eq _ _ .zz hx]
  rw [r,heat_smul]
  simp only [rhs,remainder,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

def outputCost (p : Params) (b : Pattern) (d f A M : ℝ) :=
  d*M + ‖J p b‖ * (2*inputCost d f A M)

theorem step_bound (m : ModelBound p hz U V M) (a : Speed p B d)
    (k : ForcingBound p (.pair z hz) (rhs p z l U V E B F) (inputCost d f A M*l^2)) :
    Readings p (.pair z hz) p.k (step g) (outputCost p (.pair z hz) d f A M*l^2) := by
  have e := ((m.lift.mul (l^2*B (p.T,z))).clip).add (Readings.of_X (J p (.pair z hz) g.pack))
  refine e.mono ?_
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (a.bound (p.T,z) p.last) (sq_nonneg l)) m.lift.nn
  have w := (J_bound g.pack).trans (mul_le_mul_of_nonneg_left k.norm (norm_nonneg _))
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  unfold outputCost
  linarith only [v,w]

end Drift

end Ricci5.Kummer.Main
