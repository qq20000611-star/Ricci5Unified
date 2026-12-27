import Ricci5.KummerPipeTrace
import Ricci5.KummerPipeEscape

/-! # A positive interior contact contradicts the heat equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

structure Contact (T M ε : ℝ) (F : Field) (z : Y) : Prop where
  valid : z ∈ side T
  later : 0 < z.1
  high : ∀ y ∈ side T, F y - roof M ε y ≤ F z - roof M ε z

namespace Contact
variable (h : Contact T M ε F z)
include h

theorem temporal (g : HasDerivAt (fun t => F (t,z.2)) a z.1) :
    M*speed z + ε*11 ≤ a := by
  have k := g.sub (((flow_time h.valid).const_mul M).add ((time z).const_mul ε))
  exact sub_nonneg.mp (maximum_time h.later h.valid.1.2 (fun t p => h.high (t,z.2)
    ⟨p,h.valid.2⟩) (k.hasDerivWithinAt (s:=Icc 0 T)))

theorem space (p : Curves (fun t => F (z.1,z.2+t • e j)) a) :
    a ≤ M*diagonal z j + ε*entry z.2 j := by
  apply sub_nonpos.mp
  refine (p.sub (sum ((flow_axis h.valid j).mul M) ((step h.valid j).mul ε))).nonpos ?_
  have v : Tendsto (fun t : ℝ => ‖off (z.2+t • e j)‖) (𝓝 0) (𝓝 ‖off z.2‖) := by
    simpa using! ((show Continuous (fun t : ℝ => ‖off (z.2+t • e j)‖) by
      fun_prop).tendsto (0:ℝ))
  show ∀ᶠ _ in 𝓝 0, _
  filter_upwards [v.eventually (lt_mem_nhds h.valid.2)] with t l
  simp only [zero_smul,add_zero]
  exact h.high (z.1,z.2+t • e j) ⟨h.valid.1,l⟩

theorem impossible (p : Heated F z) (u : 0 ≤ M) (v : 0 < ε) : False := by
  obtain ⟨a,k,e⟩ := p
  have g := (h.temporal e).trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h.space (k i))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,entries h.valid] at g
  linarith [mul_le_mul_of_nonneg_left (trace h.valid) u]

end Contact

end Ricci5.Pipe
