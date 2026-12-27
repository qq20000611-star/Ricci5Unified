import Ricci5.KummerBearingScaled
import Ricci5.KummerMagnifyInput

/-! # The entire Cartesian model agrees with the raw metric and its cutoff lift -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Bearing

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}
open Kummer.Forms
open scoped Quaternion
variable {a : ℝ} {B : ℍ}

variable [FlatShape]

theorem matches_raw (h : Band v) (k : 0 < r) (d : 0 < b)
    (m : 128 * scale ((r^2*b) • v) < flatNorm (r • q)) (S : ℝ) :
    Magnify.Matches r (r^2*b) (sheet (r^2/S) b) (Shelter.actual S) v q := by
  have c : ContinuousAt (fun z : Spin × C2 => flatNorm (r • z.2)) (v,q) := by
    unfold flatNorm; fun_prop
  have l : ContinuousAt (fun z : Spin × C2 => 128 * scale ((r^2*b) • z.1)) (v,q) :=
    continuousAt_const.mul ((h.rescale (mul_pos (sq_pos_of_pos k) d)).smooth.continuousAt.comp
      (f:=fun z : Spin × C2 => (r^2*b) • z.1) (x:=(v,q)) (by fun_prop))
  have g : ∀ᶠ z : Spin × C2 in 𝓝 (v,q), Band z.1 ∧
      128 * scale ((r^2*b) • z.1) < flatNorm (r • z.2) :=
    (continuousAt_fst.tendsto.eventually h.nearby).and
      (((c.sub l).eventually (lt_mem_nhds (sub_pos.mpr m))).mono fun _ j => sub_pos.mp j)
  refine ⟨k,?_,?_⟩
  · filter_upwards [g] with z p
    have e := matrix_eq (p.1.rescale (mul_pos (sq_pos_of_pos k) d)) k p.2 S
    rw [mul_smul,inv_smul_smul₀ (sq_pos_of_pos k).ne'] at e
    rw [mul_smul]
    exact e
  filter_upwards [g] with z p
  intro w
  have i := p.2
  rw [mul_smul] at i
  simp only [sheet,Shelter.actual,smul_apply,mul_smul,normalized (p.1.rescale d) k i,map_smul]

end Ricci5.Bearing
