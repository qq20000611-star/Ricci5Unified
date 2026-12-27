import Ricci5.KummerPortalTransport
import Ricci5.KummerShelterPlane

/-! # Recovering the source in a flat chart of the regular region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}

open Kummer.Main (Setup)
open AxialFamily (fits patch)
open Panel (Stage)
variable {L : Setup} {i : Stage L}

open Outside (component Reads Stem Above ρ)
open CapRead (site)
variable {y u₀ : E} {B : Site} {o : Arc}

theorem window_sample (m : Reads A y x) (t : ℝ) (U : Tensor) :
    sample (move x y (component U)) (t,y) = sample (A.take U) (t,y) := by
  have k : Tendsto (fun z => z-y) (𝓝 y) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous fun z => z-y).continuousAt
      (x:=y)).tendsto
  have e : Canvas.sectionAt (move x y (component U)) t (height y) =ᶠ[𝓝 (0,lateral y)]
      Canvas.sectionAt (A.take U) t (height y) := by
    filter_upwards [(k.comp (Canvas.near y)).eventually m.around] with a w
    simp only [Function.comp_apply,add_sub_cancel] at w
    exact congrArg decode (w.read U t)
  exact Prod.ext e.eq_of_nhds (Prod.ext e.fderiv_eq e.fderiv.fderiv_eq)

theorem Active.window (h : Active i U N) (a : 0 < ρ x)
    (e : (Outside.project x).1 ∈ Kummer.exterior patch)
    (m : t ∈ Icc 0 i.T) : See i U N Shelter.plain t x 0 := by
  obtain ⟨o,r⟩ := arc_at (x 0)
  have k := Outside.center a r
  have j : axisPt (x 0) = flat (0,x 0) := by
    ext i; fin_cases i <;> simp [axisPt,AxisHeat.e]; all_goals rfl
  rw [j] at k
  let A := Outside.window ((Outside.positive _).mp a) o
  have l : BaseMetric.Good patch A (Outside.project x) := ⟨k.mem,e⟩
  have g := BaseMetric.domain_mem l
  rw [show A.chart (Outside.project x) = flat (0,x 0) from k.chart] at g
  have z := h.reads A (t,flat (0,x 0)) g m
  simp only [height,flat.symm_apply_apply] at z
  refine ⟨⟨Shelter.plain_sound _ _,moves (Outside.smooth h.regular a m) _,?_⟩,?_⟩
  · unfold Canvas.definite
    rw [window_sample k]
    exact z.pos
  rw [motion,k.read,Canvas.output,window_sample k]
  exact z.formula

end Ricci5.Portal
