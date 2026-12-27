import Ricci5.KummerPortalFrame
import Ricci5.KummerMeridianPoint
import Ricci5.KummerMarkRescale
import Ricci5.KummerCollarSmooth

/-! # Lifting the actual affine data to the isotropically rescaled sheet -/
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

open CapScale (dilate)
open Mark (Band)

def pulled (r : ℝ) (d : Bool) : Sheet C2 :=
  ⟨fun z => Collar.pull (Mark.affine z.1 (axes r z.2)) (axes r),
    fun z => (axes r⁻¹).comp (Mark.innerMap' d z.1 (axes r z.2))⟩

theorem sound (h : Band a) (k : 0 < r) (d : Bool) (p : C2) :
    (pulled r d).Sound a p := by
  have j := Mark.bolt_smooth (p₀:=(a,p)) (f:=Prod.fst) (A:=fun z => axes r z.2)
    h contDiffAt_fst ((axes r).contDiff.contDiffAt.comp _ contDiffAt_snd) d
  refine ⟨⟨Collar.pull_smooth j.1 contDiffAt_const,contDiffAt_const.clm_comp j.2⟩,?_,
    Eventually.of_forall fun z y w => Mark.affine_symm z.1 (axes r z.2) (axes r y) (axes r w)⟩
  intro y l
  exact h.affine_positive (axes r p) (axes r y) (fun e => l (by rw [←inverse k y,e,map_zero]))

omit [FlatShape] in
theorem pull_eval (G : Mark.Tensor) (A : C2 →L[ℝ] C2) (i j : C2) :
    Collar.pull G A i j = G (A i) (A j) := rfl

omit [FlatShape] in
theorem lift_eval (a : Spin) (d : Bool) (q : C2) (w : Spin) :
    Mark.innerMap' d a q w = Mark.innerField d a w q := rfl

theorem match_cap (h : Band a) (k : 0 < r) (d : Bool) (q : C2) :
    Magnify.Matches r (r^2) (Meridian.patch d) (pulled r d) a q := by
  have j : ∀ᶠ z : Spin × C2 in 𝓝 (a,q), Band z.1 :=
    continuousAt_fst.tendsto.eventually h.nearby
  refine ⟨k,?_,?_⟩
  · filter_upwards [j] with z m
    apply ContinuousLinearMap.ext; intro i
    apply ContinuousLinearMap.ext; intro y
    simp only [Meridian.patch,pulled,pull_eval]
    rw [scales k,apply_axes,apply_axes,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      m.dilate_affine k]
    field_simp
  filter_upwards [j] with z m
  intro w
  simp only [Meridian.patch,pulled,ContinuousLinearMap.comp_apply,lift_eval]
  rw [scales k,m.inner_scaled k,←scales k,inverse k]

end Ricci5.Portal
