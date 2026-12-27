import Ricci5.KummerOuterContact

/-! # Trace incompatibility of a positive interior contact with the heat equation -/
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

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

def Heated (F : Field) (z : Y) :=
  ∃ u : Ix → ℝ, (∀ i, Curves (fun t => F (z.1,z.2+t • e i)) (u i)) ∧
    HasDerivAt (fun s => F (s,z.2)) (∑ i, u i) z.1

theorem Contact.thermal (h : Contact B T k F z)
    (d : HasDerivAt (fun s => F (s,z.2)) a z.1) :
    k*charge B ≤ a := by
  have q := d.sub ((((hasDerivAt_id' z.1).const_mul (charge B)).const_add
    (poleValue B z.2)).const_mul k)
  rw [mul_one] at q
  apply sub_nonneg.mp
  refine maximum_time h.time h.top.2 ?_ (q.hasDerivWithinAt (s:=Icc 0 T))
  intro s p
  change F (s,z.2) - k*(poleValue B z.2 + charge B*s) ≤ F z - k*(poleValue B z.2+charge B*z.1)
  rw [h.equal,sub_self]
  exact sub_nonpos.mpr (h.le (s,z.2) p h.away)

theorem Contact.spatial (h : Contact B T k F z) (b : UpperTest B z.2)
    (d : Curves (fun t => F (z.1,z.2+t • e j)) a) : a ≤ k*b.d j := by
  apply sub_nonpos.mp
  refine (d.sub (((b.second j).addConst (charge B*z.1)).mul k)).nonpos ?_
  have u : Tendsto (fun t : ℝ => z.2+t • e j) (𝓝 0) (𝓝 z.2) := by
    simpa using! (tendsto_const_nhds (x:=z.2)).add
      ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).smul (tendsto_const_nhds (x:=e j)))
  show ∀ᶠ _ in 𝓝 0, _
  filter_upwards [u.eventually b.localBound,
    u.eventually (B.radius.cont.continuousAt.eventually (lt_mem_nhds h.away))] with t l p
  simp only [zero_smul,add_zero,b.value,h.equal,sub_self]
  exact sub_nonpos.mpr ((h.le (z.1,z.2+t • e j) h.top p).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left l _) h.pos.le))

theorem Contact.impossible (h : Contact B T k F z) (e : Heated F z) : False := by
  obtain ⟨b⟩ := upper_exists h.away
  obtain ⟨u,p,t⟩ := e
  have d := (h.thermal t).trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h.spatial b (p i))
  rw [← Finset.mul_sum] at d
  exact (not_lt.mpr d) (mul_lt_mul_of_pos_left b.lap h.pos)

end Ricci5.Outer
