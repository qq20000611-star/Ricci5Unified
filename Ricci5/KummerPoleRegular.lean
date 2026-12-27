import Ricci5.KummerPeriodPoles
import Ricci5.KummerFramingEstimates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth local period frames and common relative charts on compact annuli. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric
namespace PoleFrame
open private quat_smoothAt from Ricci5.KummerPeriodFraming
open private component_bound from Ricci5.KummerFramingEstimates
local notation "∞" => (⊤ : ℕ∞)

theorem mag_cont : Continuous magnitude := by
  simp_rw [funext mag]
  fun_prop

theorem mag_smooth {p : Period} (hp : 0 < magnitude p) : ContDiffAt ℝ ∞ magnitude p := by
  rw [mag] at hp
  rw [funext mag]
  exact ((((contDiff_apply ℝ ℝ 0).contDiffAt.pow 2).add
    ((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2)).add
    ((contDiff_apply ℝ ℝ 2).contDiffAt.pow 2)).sqrt (Real.sqrt_pos.mp hp).ne'

theorem part_smooth {p : Period} (hp : 0 < magnitude p) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun q => unitPart q i) p :=
  (contDiff_apply ℝ ℝ i).contDiffAt.div (mag_smooth hp) hp.ne'

theorem spin_smooth {p : Period} {s : Bool} (hp : p ∈ domain s) :
    ContDiffAt ℝ ∞ (spin s) p := by
  have a := part_smooth hp.1 0
  have b := part_smooth hp.1 1
  have c := part_smooth hp.1 2
  have pos := rad_pos hp.2
  have d : ContDiffAt ℝ ∞ (fun q => rad s (unitPart q 0)) p := by
    cases s
    · exact contDiffAt_const.mul (contDiffAt_const.add a)
    · exact contDiffAt_const.mul (contDiffAt_const.sub a)
  have e : ContDiffAt ℝ ∞ (fun q => seed s (unitPart q 0) (unitPart q 1) (unitPart q 2)) p := by
    cases s
    · exact quat_smoothAt (contDiffAt_const.add a) contDiffAt_const c.neg b
    · exact quat_smoothAt c.neg b (contDiffAt_const.sub a) contDiffAt_const
  exact ((d.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne').smul e

theorem domain_open (s : Bool) : IsOpen (domain s) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  have a := mag_cont.continuousAt (x:=p)
  have b := (part_smooth hp.1 0).continuousAt
  have hb : ∀ᶠ q in 𝓝 p, facing s (unitPart q 0) := by
    cases s
    · exact continuousAt_const.eventually_lt b hp.2
    · exact b.eventually_lt continuousAt_const hp.2
  exact (continuousAt_const.eventually_lt a hp.1).and hb

theorem scale {p : Period} {s : Bool} (hp : p ∈ domain s) {r : ℝ} (hr : 0 < r) :
    r • p ∈ domain s ∧ spin s (r • p) = spin s p := by
  have eq (i) : unitPart (r • p) i = unitPart p i := by
    rw [unitPart,magnitude_scale _ hr,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hr.ne']
    rfl
  exact ⟨⟨by rw [magnitude_scale _ hr]; exact mul_pos hr hp.1,by rw [eq]; exact hp.2⟩,
    by simp only [spin,eq]⟩

def annulus (c C : ℝ) := {p : Period | magnitude p ∈ Icc c C}

theorem compact_annulus (c C : ℝ) : IsCompact (annulus c C) := by
  have inc : annulus c C ⊆ Icc (fun _ => -C) (fun _ => C) := by
    intro p hp
    have b (i) := abs_le.mp ((component_bound p i).trans hp.2)
    exact ⟨fun i => (b i).1,fun i => (b i).2⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage mag_cont) inc

theorem uniform_domain {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ annulus c C, ∃ s : Bool, ∀ q ∈ ball p r,
      q ∈ domain s ∧ magnitude q ∈ Ioo (c/2) (2*C) := by
  let U (s : Bool) := domain s ∩ magnitude ⁻¹' Ioo (c/2) (2*C)
  have op (s) : IsOpen (U s) := (domain_open s).inter (isOpen_Ioo.preimage mag_cont)
  have inc : annulus c C ⊆ ⋃ s, U s := by
    intro p hp
    obtain ⟨s,_,hit⟩ := cover (hc.trans_le hp.1)
    exact mem_iUnion.mpr ⟨s,hit,(half_lt_self hc).trans_le hp.1,hp.2.trans_lt (by linarith)⟩
  exact lebesgue_number_lemma_of_metric (compact_annulus c C) op inc

end PoleFrame

end Ricci5.Kummer.Forms
