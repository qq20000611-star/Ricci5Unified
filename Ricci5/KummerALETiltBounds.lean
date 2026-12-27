import Ricci5.KummerALETilt

/-! # Simultaneous bounds on all mixed derivatives of the marked shifted metric -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

variable [FlatShape]

theorem tilt_smooth {z : EndPoint} (ht : 0 ≤ z.1) (h : 0 < flatNorm z.2.1) :
    ContDiffAt ℝ ∞ tiltedData z := by
  let f (y : EndPoint) : EndPoint := (y.1,y.2.1,translated y,y.2.2.2)
  have s := end_smooth (z:=z) ht h
  have g : ContDiffAt ℝ ∞ translated z :=
    contDiffAt_snd.snd.fst.sub (contDiffAt_fst.smul s.snd)
  have j : ContDiffAt ℝ ∞ f z :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (g.prodMk contDiffAt_snd.snd.snd))
  have k : ContDiffAt ℝ ∞ (fun w => endMetric w.1 w.2.1 (translated w)) z :=
    ((end_smooth (z:=f z) ht h).comp z j).fst
  have v : ContDiffAt ℝ ∞ (fun w => flatNorm (endData w).2) z :=
    ((normSq_smooth.contDiffAt.comp z s.snd.fst).add
      (normSq_smooth.contDiffAt.comp z s.snd.snd))
  have c : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have l : ContDiffAt ℝ ∞ (fun w : EndPoint => radialLinear (endData w).2 w.2.2.1) z := by
    exact ((c.contDiffAt.comp z s.snd.fst).mul contDiffAt_snd.snd.fst.fst).add
      ((c.contDiffAt.comp z s.snd.snd).mul contDiffAt_snd.snd.fst.snd)
  exact k.add ((contDiffAt_fst.mul v).sub
    (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z l)))

theorem tilt_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ endWindow, ‖iteratedFDeriv ℝ n tiltedData z‖ ≤ C := by
  have h : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n tiltedData z‖) endWindow := by
    intro z k
    have i : 0 < flatNorm z.2.1 := (by norm_num : (0:ℝ) < 1/2).trans_le k.2.1.1
    exact ((tilt_smooth (z:=z) k.1.1 i).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨C,H⟩ := end_compact.bddAbove_image h
  exact ⟨max 0 C,le_max_left _ _,fun _ k => (H (mem_image_of_mem _ k)).trans (le_max_right _ _)⟩

end Ricci5.ALE
