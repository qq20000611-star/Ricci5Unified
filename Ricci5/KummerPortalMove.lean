import Ricci5.KummerPortalStage
import Ricci5.KummerPortalScale
import Ricci5.KummerOutsideHeat
import Ricci5.KummerLensLayer
import Ricci5.KummerCanvasImport

/-! # Translation of the physical reader and its two-jet -/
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

def move (x y : E) (V : J → Field) (c : J) (z : Y) := V c (z.1,x+(z.2-y))

omit [FlatShape] in
theorem motion (x y : E) (W : J → Field) (t : ℝ) :
    live (move x y W) (t,y) = live W (t,x) := by
  funext j
  simp only [move,live,sub_self,add_zero]

omit [FlatShape] in
theorem moves (g : ∀ j, Smooth T (V j) (t,x)) (y : E) (j : J) :
    Smooth T (move x y V j) (t,y) := by
  have h : Smooth T (V j) (AtlasHeat.change (Outside.slide x y).φ (t,y)) := by
    change Smooth _ _ ((Outside.slide x y).map t)
    rw [Outside.slide_eq]
    exact g j
  exact h.comp (g:=(Outside.slide x y).φ) (z:=(t,y)) ((Outside.slide x y).smooth.of_le (by norm_num))

omit [FlatShape] in
theorem moved (g : ∀ j, Smooth T (V j) (t,x)) (y : E) :
    sample (move x y V) (t,y) = sample V (t,x) := by
  have a : (Lens.zoom 0 1 (x-y)).act (t,y) = (t,x) := by
    simp [Lens.zoom,Lens.Map.act,Lens.Map.clock,Lens.dilation]
  have k : ∀ j, Smooth T (V j) ((Lens.zoom 0 1 (x-y)).act (t,y)) := by rwa [a]
  have n : move x y V = Lens.inspectAll 1 0 1 (x-y) V := by
    funext c z
    simp [move,Lens.inspectAll,Lens.inspect,Lens.zoom,Lens.Map.act,Lens.Map.clock,
      Lens.dilation,show x-y+z.2 = x+(z.2-y) by abel]
  rw [←Canvas.transform_eq (moves g y),←Canvas.transform_eq g,Lens.layers (moves g y) k n,a,one_smul]
  simp [Jet.dilate]
  rfl

end Ricci5.Portal
