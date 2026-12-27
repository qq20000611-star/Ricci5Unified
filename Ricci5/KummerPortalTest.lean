import Ricci5.KummerPortalWindow
import Ricci5.KummerPortalInside
import Ricci5.KummerBearingStill

/-! # Pointwise tests in the physical jets for the cap and exterior readers -/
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

theorem See.test (h : See i U N K t x p) (u : Active i U N)
    (e : 0 < ρ x) (j : t ∈ Icc 0 i.T) (m : H.Sound w.value q)
    (f : Magnify.Matches r s H K w.value q)
    (a : Magnify.Related r s (Rhythm.line L i.l i.H t (x 0)) w) (l : p = r • q) :
    Test (H.input w q) ((sample (component U) (t,x)).dilate r)
      (r^2 • live (component N) (t,x)) := by
  have g := Law.test h m f a (by simp only [lateral,flat.symm_apply_apply,l])
  rw [moved (Outside.smooth u.regular e j),motion] at g
  exact g

theorem plain_input (v w : Stroke) (q p : C2) :
    Shelter.plain.input v q = Shelter.plain.input w p := by
  unfold Sheet.input Sheet.twist Sheet.lock Sheet.back Sheet.shear Sheet.dt Sheet.advect
    Sheet.slope Sheet.horizontal Sheet.mixed Sheet.generator Sheet.ambient Sheet.product
    Pencil.along Pencil.ticks Shelter.plain Kummer.Residual.spatial Foliation.drift
  simp

theorem Active.euclidean (h : Active i U N) (e : 0 < ρ x)
    (f : (Outside.project x).1 ∈ Kummer.exterior patch)
    (j : t ∈ Icc 0 i.T) (k : 0 < r) (v : Stroke) (q : C2) (a : ℝ) :
    Test ((Bearing.sheet a 0).input v q) ((sample (component U) (t,x)).dilate r)
      (r^2 • live (component N) (t,x)) := by
  have m : ∀ b, Magnify.Matches r 1 Shelter.plain Shelter.plain b 0 := by
    intro b
    refine ⟨k,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ _ => ?_⟩
    simp [Shelter.plain]
  have g := (h.window e f j).test h e j (Shelter.plain_sound _ _) (m _)
    (Magnify.adjust _ _ one_ne_zero) (smul_zero r).symm
  rw [Bearing.at_zero]
  rw [plain_input _ v _ q] at g
  exact g

end Ricci5.Portal
