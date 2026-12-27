import Ricci5.KummerBoltTraceVanish
import Ricci5.KummerBoltFrameDeck
import Ricci5.KummerCapReadVertical

/-! # The transverse block in the two regular charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTensor

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value assign flat)
open AxisHeat (E Field Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}

abbrev Data := Bool → C2 → Fibre

def sectionAt (D : (J → Field) → Y → Fibre) (U : Bool → J → Field) (t u : ℝ) : Data :=
  fun d p => D (U d) (place t u p)

def H (S : Data) (d : Bool) (p : C2) : Form C2 := CapRead.block (S d p)

variable [FlatShape]

theorem jac_embed (a : p.1 ≠ 0) (v : C2) :
    CapLimit.jac p (CapRead.embed v) = CapRead.embed (fderiv ℂ affineChange p v) := by
  have l := (((affineChange_analytic a).differentiableAt (by simp)).hasFDerivAt.restrictScalars
    ℝ).fderiv
  simp only [CapLimit.jac,Reframe.apply_lift,CapRead.embed_eq,BaseMetric.lateral,BaseMetric.height,
    flat.symm_apply_apply,l,ContinuousLinearMap.coe_restrictScalars']

theorem match_of {S : Data} (g : ∀ p : C2, p.1 ≠ 0 →
    S false p = assign (CapLimit.jac p) (S true (affineChange p))) : BoltFrame.Match (H S) := by
  intro p l i j
  simp only [H,CapRead.block_eq,g p l,ProductAtlas.assign_value,jac_embed l]

variable (k : Model V T M U)
include k

theorem classical (a : t < T) (u : ℝ) : BoltFrame.Classical (H (sectionAt live U t u)) := by
  refine ⟨match_of (fun p h => k.compatible a u false p h),?_,fun _ _ => CapRead.symmetric _⟩
  intro d
  apply CapRead.block.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  have l : ContDiff ℝ 2 (AtlasHeat.slice (U d j) t) := contDiff_iff_contDiffAt.mpr (k.slice a d j)
  exact l.comp (show ContDiff ℝ 2 (fun p : C2 => flat (p,u)) by fun_prop)

end Ricci5.BoltTensor
