import Ricci5.KummerAgesRoom

/-! # Admissible translated windows about any interior point -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ages

open Kummer.AxisHeat Cylinder Upgrade
open Microscope (atTime)
open Survey (origin)
variable {p : Ultrafilter ℕ} {D τ σ δ : ℕ → ℝ} {b : Bool} {T t r : ℝ} {z y : Y}

namespace Interval
variable (a : Interval p D τ σ δ b T t)
include a

theorem window (g : z.1 < T) (m : b = true → 0 < z.1) :
    Optics.Timed p 1 D (fun i => origin (σ i) (δ i) z) δ (Puncture.mark z) := by
  obtain ⟨s,k,l⟩ := exists_between g
  obtain ⟨r,d,u⟩ : ∃ r, r < z.1 ∧ (b = true → 0 < r) := by
    by_cases j : b = true
    · exact ⟨_,half_lt_self (m j),fun _ => half_pos (m j)⟩
    exact ⟨z.1-1,by linarith,fun e => False.elim (j e)⟩
  have h : Tendsto (fun y : ℕ × Y => Puncture.bias z + y.2.1)
      (joint p 1 (Puncture.mark z)) (𝓝 z.1) := by
    have t := (continuousAt_fst.tendsto.comp
      ((joint_snd (l:=(p : Filter ℕ)) (T:=1) (z:=Puncture.mark z)).mono_right
        nhdsWithin_le_nhds)).const_add (Puncture.bias z)
    simpa [Puncture.mark,Puncture.bias,sub_add_cancel,Function.comp_def] using t
  refine ⟨a.pos,Puncture.in_slab _,?_⟩
  filter_upwards [joint_fst.eventually (a.positive r u),joint_fst.eventually (a.look s l),
    h.eventually (Icc_mem_nhds d k)] with y q e v
  have b := mul_le_mul_of_nonneg_left v.1 (sq_nonneg (δ y.1))
  have j := mul_le_mul_of_nonneg_left v.2 (sq_nonneg (δ y.1))
  unfold atTime origin at *
  constructor <;> linarith

theorem delay (u : ℝ) : ∃ C, ∀ᶠ i in p, |σ i + δ i^2*u - τ i| ≤ C*δ i^2 := by
  have r := (a.spot.const_sub u).abs
  refine ⟨|u-t|+1,?_⟩
  filter_upwards [r.eventually (ge_mem_nhds (lt_add_one _)),a.pos] with i e k
  have q := sq_pos_of_pos k
  rw [←div_le_iff₀ q,←abs_of_pos q,←abs_div]
  rw [abs_of_pos q]
  refine le_trans (le_of_eq (congrArg abs ?_)) e
  field_simp; ring

end Interval

end Ricci5.Ages
