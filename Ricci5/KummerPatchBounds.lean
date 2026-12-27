import Ricci5.KummerPatchTransfer
import Ricci5.KummerPatchReadings
import Ricci5.KummerHolderCubes
import Ricci5.KummerHolderWeight
import Ricci5.KummerTestSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At a fixed background, one small closed ball in every valid
solution patch suffices to bound all geometric source tests. The
comparison constant may depend on the background and the atlas. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Localize

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α s δ B : ℝ}

/-- The full weight and all core, shell and window tests are included. -/
def PatchComparison (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α s C : ℝ) : Prop :=
  ∀ {B : ℝ} {f : OneForm}, 0 ≤ B → PatchBound P p ν α s B f → TestBound P ν α (C*B) f

namespace PatchBound

theorem sequence (valid : ∀ y, (p y).valid P y δ) (hs : 0 < s)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) {u : ℕ → OneForm}
    (h : ∀ n, PatchBound P p ν α s B (u n)) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ n, TestBound P ν α F (u n) := by
  let D : HolderFamily α := ⟨u,fun _ _ => transfer valid hs ha hb h⟩
  obtain ⟨M,hm,b⟩ := D.weight_bound P ν ha hb
  obtain ⟨N,_,c⟩ := family_holder_charts_bounded P ν D lo ha hb
  have hn := hm.trans (le_max_left M N)
  exact ⟨_,hn,fun n => ⟨hn,fun y => (b n y).trans (le_max_left _ _),
    ForcingBound.mono (c n) (le_max_right _ _)⟩⟩

theorem unit_bound (valid : ∀ y, (p y).valid P y δ) (hs : 0 < s)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, PatchBound P p ν α s 1 f → TestBound P ν α C f := by
  by_contra! h
  choose u good bad using fun n : ℕ => h (n+1) (by positivity)
  obtain ⟨F,_,bound⟩ := sequence valid hs lo ha hb good
  obtain ⟨n,hn⟩ := exists_nat_gt F
  exact bad n ((bound n).mono (by linarith))

theorem scale_unit {f : OneForm} (h : PatchBound P p ν α s B f) (pos : 0 < B) :
    PatchBound P p ν α s 1 (B⁻¹ • f) := by
  intro y j
  rw [SchauderPatch.read_smul]
  refine ⟨zero_le_one,?_,?_⟩
  · intro x hx
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos)]
    exact (mul_le_mul_of_nonneg_left ((h y j).sup x hx)
      (inv_pos.mpr pos).le).trans_eq (inv_mul_cancel₀ pos.ne')
  · intro x hx z hz
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos)]
    rw [mul_left_comm,one_mul]
    exact (mul_le_mul_of_nonneg_left ((h y j).osc x hx z hz) (inv_pos.mpr pos).le).trans_eq
      (inv_mul_cancel_left₀ pos.ne' _)

theorem comparison (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (hs : 0 < s)
    (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ C : ℝ, 0 < C ∧ PatchComparison P p ν α s C := by
  obtain ⟨C,hC,unit⟩ := unit_bound valid hs lo ha hb
  refine ⟨C,hC,?_⟩
  intro B f hB h
  rcases hB.eq_or_lt with e|pos
  · subst B
    have z : f = 0 := by
      apply patch_read_ext (ν:=ν+2) valid hd
      intro y
      rw [← patchReadLinear_apply P (p y) (ν+2) 0,map_zero]
      funext j
      exact abs_nonpos_iff.mp ((h y j).sup _ (mem_closedBall_self hs.le))
    rw [z,mul_zero]
    exact TestBound.zero _ _ _
  · have b := (unit _ (h.scale_unit pos)).smul B
    rwa [smul_inv_smul₀ pos.ne',abs_of_pos pos,mul_comm B] at b

end PatchBound
end Ricci5.Kummer.RealGeometry
