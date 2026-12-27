import Ricci5.KummerPortalRebase
import Ricci5.KummerOutsideEverywhere
import Ricci5.KummerReframeDerivative
import Ricci5.KummerShelterPhysical

/-! # The physical punctured underlying sheet and the affine chart -/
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

theorem across (g : Mark.Band a) (j : lead d q ≠ 0) (b : Tip) :
    Mount.Fits (Shelter.actual patch) (Canvas.plate patch (.cap b d)) (encodeFlat d) a q := by
  have h : Continuous (lead d) := by
    cases d
    · exact continuous_fst
    · exact continuous_snd
  have l : ∀ᶠ z : Spin × C2 in 𝓝 (a,q), Mark.Band z.1 ∧ lead d z.2 ≠ 0 :=
    (continuousAt_fst.eventually g.nearby).and
      (continuousAt_snd.eventually (h.continuousAt.eventually_ne j))
  refine ⟨Reframe.encode_smooth j,?_,?_⟩
  · filter_upwards [l] with z m y w
    exact ((Collar.match_of patch m.1 m.2 rfl).tensor y w).symm
  filter_upwards [l] with z m w
  exact ((Collar.match_of patch m.1 m.2 rfl).velocity w).symm

theorem relative (e : (A.convert (site b d o)) =ᶠ[𝓝 u₀] Outside.coords d q t u₀) :
    A.convert (site b d o) ∘ (Outside.slide u₀ (flat (q,t))).φ =ᶠ[𝓝 (flat (q,t))]
      (fun z => flat (encodeFlat d (lateral z),height z)) := by
  have l : Tendsto (Outside.slide u₀ (flat (q,t))).φ (𝓝 (flat (q,t))) (𝓝 u₀) := by
    simpa only [starts] using (derivative u₀ (flat (q,t)) (flat (q,t))).continuousAt.tendsto
  filter_upwards [l.eventually e] with z j
  rw [Function.comp_apply,j]
  simp only [Outside.coords,Outside.slide,add_sub_cancel_left,lateral,height,map_sub,
    flat.symm_apply_apply,Prod.fst_sub,Prod.snd_sub,add_sub_cancel]

end Ricci5.Portal
