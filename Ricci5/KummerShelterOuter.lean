import Ricci5.KummerShelterRelation

/-! # Saturation of both marking maps beyond the rotating annulus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

open Twisted
open Ribbon (flow pad push)

open Collar
variable {a : ℝ}

open Kummer.Forms

def Far (η : ℝ) (v : Spin) (q : C2) := 128 * scale v < η * flatNorm q

omit [FlatShape] in
theorem Far.pos (g : Far η v q) (h : Band v) : 0 < η :=
  pos_of_mul_pos_left ((mul_pos (by norm_num : (0:ℝ) < 128) h.scale_pos).trans g)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

omit [FlatShape] in
theorem Far.open_at (g : Far η v q) (h : Band v) :
    ∀ᶠ z : Pair in 𝓝 (v,q), Band z.1 ∧ Far η z.1 z.2 := by
  have l : ContinuousAt (fun z : Pair => η*flatNorm z.2) (v,q) := by unfold flatNorm; fun_prop
  have m : ContinuousAt (fun z : Pair => 128*scale z.1) (v,q) :=
    continuousAt_const.mul (h.smooth.continuousAt.comp (f:=Prod.fst) (x:=(v,q)) continuousAt_fst)
  exact (continuousAt_fst.tendsto.eventually h.nearby).and
    (((l.sub m).eventually (lt_mem_nhds (sub_pos.mpr g))).mono fun _ k => sub_pos.mp k)

theorem fixed (h : Band v) (g : Far η v q) :
    forward η (v,q) = rotate (PeriodFrame.lift v) q ∧
    inverse η (v,q) = rotate (star (PeriodFrame.lift v)) q := by
  have d := g.pos h
  have l : 2*magnitude (param (v,η)) < flatNorm q := by
    rw [param,magnitude_scale _ (inv_pos.mpr d),guide_area h,mul_left_comm,
      inv_mul_lt_iff₀ d]
    unfold Far at g
    linarith
  have a : PeriodFrame.lift (param (v,η)) = PeriodFrame.lift v := by
    rw [param,lift_scale _ (inv_pos.mpr d),guide_lift h]
  have t := (allowed (p:=(v,η)) h d).outer l
  rw [a] at t
  simp only [forward,inverse,wind,unwind,ite_eq_left d]
  exact ⟨t.1.eq_of_nhds,t.2.eq_of_nhds⟩

end Ricci5.Shelter
