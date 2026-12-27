import Ricci5.KummerTipPatchPoint
import Ricci5.KummerFramePoint

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The supporting point of a patch reading is unique. A physical chart
that realizes the same reading therefore lies in the prescribed tip or
the flat exterior, even when it uses a different background metric. -/
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P Q : BackgroundScale} {A : SchauderPatch} {δ : ℝ}
  {y : Resolved} {x : R} {g : R → Mat}

theorem site_patch_point_eq {z : Resolved} (s : RoughSite Q g (fun f => A.read P 1 f) x)
    (a : s.index.domain) (ha : s.param x = a.val)
    (test : ∀ f h : OneForm, f z = h z → A.read P 1 f x = A.read P 1 h x) :
    s.index.param a = z := by
  classical
  obtain ⟨f,hf⟩ := s.read_nonzero
  by_contra ne
  let h : OneForm := fun w => if w = z then f w else 0
  have atSite := site_read_point s a ha h 0 (by simp [h,ne])
  have zero : A.read P 1 0 = 0 := (patchReadLinear P A 1).map_zero
  apply hf
  rw [test f h (by simp [h]),atSite,zero]
  rfl

theorem site_patch_at (valid : A.valid P y δ) (hx : x ∈ ball A.center δ)
    (s : RoughSite Q g (fun f => A.read P 1 f) x)
    (a : s.index.domain) (ha : s.param x = a.val) :
    PatchAt P A (s.index.param a) := by
  obtain ⟨z,test,zone⟩ := patch_point_exists valid hx
  rw [site_patch_point_eq s a ha test]
  exact zone

end Ricci5.Kummer.RealGeometry
