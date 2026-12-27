import Ricci5.KummerTorusEncode
import Ricci5.KummerRegularCenter
import Ricci5.KummerPatchRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common formula for the centers and translated readings of all
solution charts other than the cap. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

def CapPatch : SchauderPatch → Prop
  | .cap .. => True
  | _ => False

theorem regular_reading {P : BackgroundScale} {y : Resolved} {δ : ℝ}
    {A : SchauderPatch} (valid : A.valid P y δ) (nc : ¬ CapPatch A) :
    ∃ t : Torus, quotientPoint t = blowdown y ∧ ∀ d : E, ‖(A.scale P)⁻¹ • d‖ ≤ δ →
      ∀ ν : ℝ, ∀ u : OneForm, A.read P ν u (A.center + (A.scale P)⁻¹ • d) =
        (A.scale P)^ν • onTorus u (t + wrap d) := by
  cases A with
  | cap b i z => exact (nc trivial).elim
  | flat v =>
    refine ⟨wrap v,valid.1.1,?_⟩
    intro d _ ν u
    simp only [SchauderPatch.scale,SchauderPatch.center,inv_one,one_smul,Real.one_rpow,
      SchauderPatch.read,← FlatHodge.wrap_add]
    rfl
  | cone b i r z =>
    refine ⟨_,cone_torus_center valid.1.1,?_⟩
    intro d hd ν u
    have mem : coord z + r⁻¹ • d ∈ closedBall (coord z) δ := by
      rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    rw [SchauderPatch.center,SchauderPatch.scale,cone_read_torus valid mem,
      cone_wrap_translate b _ _ valid.1.1.1]

end Ricci5.Kummer.RealGeometry
