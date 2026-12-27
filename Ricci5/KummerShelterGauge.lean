import Ricci5.KummerShelterRotation
import Ricci5.KummerMarkFar

/-! # Removal of the zero-area lift by the full marking -/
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

open Kummer.Forms

omit [FlatShape] in
theorem push (h : Band v) (q y : C2) :
    Ribbon.push rotateAt (v,q) y = rotate (PeriodFrame.lift v) y := by
  rw [Ribbon.push,rotate_d h]
  simp [spin,ALE.orbit,ALE.slant,ALE.twist,ALE.coverVector,Prod.mk_zero_zero]

theorem pair (h : Band v) (i j : C2) :
    euclid (rotate (PeriodFrame.lift v) i) (rotate (PeriodFrame.lift v) j) = euclid i j := by
  rw [euclid_symm.polar,euclid_symm.polar i j,←map_add]
  simp only [euclid_diag,isometry h.unit]

theorem covers_plain (h : Band v) (k : 0 < flatNorm q) :
    Ribbon.Covers (base 0) plain rotateAt (v,q) := by
  have a : ContinuousAt (fun z : Spin × C2 => flatNorm z.2) (v,q) := by
    unfold flatNorm; fun_prop
  have m : ∀ᶠ z : Spin × C2 in 𝓝 (v,q), Band z.1 ∧ 0 < flatNorm z.2 :=
    (continuousAt_fst.tendsto.eventually h.nearby).and (a.eventually (lt_mem_nhds k))
  refine ⟨rotate_smooth h _,?_,?_⟩
  · filter_upwards [m] with z g
    intro i j
    rcases z with ⟨t,y⟩
    rw [push g.1,push g.1]
    simp only [base,plain,zero_mul,Twisted.cone_zero g.2,pair g.1]
  filter_upwards [m] with z g
  intro w
  rcases z with ⟨t,y⟩
  have l : ALE.turn 0 (flatNorm y) = 1 := by
    simp [ALE.turn,ALE.rad_sq,Real.sqrt_sq g.2.le,g.2.ne']
  rw [Ribbon.flow,rotate_d g.1]
  simp [base,plain,lift,bundle_apply,ALE.coverShift,l,ALE.orbit]

theorem zero (h : Band u.value) (k : 0 < flatNorm q) (y z : Canvas.Room) :
    ((base 0).input u q).free Canvas.frame y z = 0 := by
  rw [(covers_plain h k).free (sound h k 0) (plain_sound _ _) (ContinuousLinearEquiv.refl ℝ C2)
    Canvas.frame Canvas.frame,flat]

end Ricci5.Shelter
