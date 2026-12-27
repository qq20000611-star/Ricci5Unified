import Ricci5.KummerBianchiJets
import Ricci5.KummerBianchiGerm
import Ricci5.KummerTipPatchPoint
import Ricci5.KummerFramePoint

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Restrict a Bianchi source to a single exceptional component.
Cap and cone readings identify the same tip as the corresponding center.
A flat patch has zero variation, so its source is zero independently
of the tip selected at the center of the patch. -/
noncomputable section
open Metric Filter
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice

def tipSourceRows (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν : ℝ) (t : Tip) (n : ℕ) (b : ℝ) : PatchRows :=
  fun y => if tipAt y = t then bianchiJetRows P p ν n b y else 0

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν δ b : ℝ}

theorem bianchiJetRows_flat (P : BackgroundScale) (ν b : ℝ) {y : Resolved} {a : E}
    (flat : p y = .flat a) (x : E) : bianchiJetRows P p ν 0 b y x = 0 := by
  have rate : areaRate P (.flat a) b = 0 := by
    funext q
    ext i j
    simp [areaRate, areaEntry, areaMatrix, SchauderPatch.metric]
  have van : bianchi (radialMetric P (.flat a) b) 0 x = 0 := by
    have e := bianchi_scale_germ (g:=radialMetric P (.flat a) b) (x:=x)
      (T:=0) (U:=0) (c:=0) EventuallyEq.rfl (Eventually.of_forall fun _ => (zero_smul ℝ _).symm)
    exact e.trans (zero_smul ℝ _)
  rw [bianchiJetRows_zero, bianchiRows, flat, radialGauge, rate, van, smul_zero]

theorem tip_source_frame (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (law : FrameLaw P p (ν+2) δ (bianchiJetRows P p ν 0 b)) (t : Tip) :
    FrameLaw P p (ν+2) δ (tipSourceRows P p ν t 0 b) := by
  intro y x hx z T e
  have row := law y x hx z T e
  have branch : tipAt y = tipAt z ∨ bianchiJetRows P p ν 0 b y x = 0 := by
    obtain ⟨q,test,zone⟩ := patch_point_exists (valid y) hx
    obtain ⟨r,read,center⟩ := patch_point_exists (valid y) (mem_ball_self hd)
    rw [frame_point_eq valid hd hx e test] at zone
    rw [center_site_eq (valid y) hd read] at center
    cases h : p y with
    | flat a => exact Or.inr (bianchiJetRows_flat P ν b h x)
    | cap k i a =>
      rw [h] at center zone
      exact Or.inl (Eq.trans center (Eq.symm zone))
    | cone k i r a =>
      rw [h] at center zone
      exact Or.inl (Eq.trans center (Eq.symm zone))
  rcases branch with same | zero
  · by_cases eq : tipAt z = t
    · simpa only [tipSourceRows, same, ite_eq_left eq] using row
    · simp only [tipSourceRows, same, ite_eq_right eq, Pi.zero_apply, map_zero]
  · have van := row.symm.trans zero
    by_cases h : tipAt y = t <;> by_cases k : tipAt z = t <;>
      simp [tipSourceRows,h,k,zero,van]

end Ricci5.Kummer.RealGeometry
