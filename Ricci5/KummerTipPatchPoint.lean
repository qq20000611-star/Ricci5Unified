import Ricci5.KummerTipChoice
import Ricci5.KummerAreaSite
import Ricci5.KummerSiteCenter

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each rescaled chart reading is supported at one physical point of
the resolution. In the cap and cone the point belongs to the chosen
tip, while the outer charts stay in the flat exterior. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open FlatHodge hiding OneForm

def PatchAt (P : BackgroundScale) (A : SchauderPatch) (z : Resolved) : Prop :=
  match A with
  | .cap b .. | .cone b .. => tipAt z = b
  | .flat _ => z ∈ exterior P.S

variable {P : BackgroundScale} {A : SchauderPatch} {y : Resolved} {δ : ℝ} {x : R}

theorem patch_point_closed (valid : A.valid P y δ) (hx : x ∈ closedBall A.center δ) :
    ∃ z : Resolved, (∀ f g : OneForm, f z = g z → A.read P 1 f x = A.read P 1 g x) ∧
      PatchAt P A z := by
  cases A with
  | cap b i _ =>
    have inside : x ∈ capDomain P := valid.2.2 hx
    let q : affineDomain := ⟨CapHodgeScale.linear P.a (coord.symm x),inside.1⟩
    refine ⟨chartParam b i q,?_,tipAt_cap b i q⟩
    intro f g same
    have eq : representative f (.cap b i) (CapHodgeScale.linear P.a (coord.symm x)) =
        representative g (.cap b i) (CapHodgeScale.linear P.a (coord.symm x)) := by
      rw [representative_at f (.cap b i) q, representative_at g (.cap b i) q]
      exact congrArg (chartCoeffs ((ChartIndex.cap b i).atParam q)) same
    simp only [SchauderPatch.read, realCap, asReal, capNormal, CapHodgeScale.pull, eq]
  | cone b i r _ =>
    have hr : 0 < r := valid.1.1.1
    have inside : x ∈ coneDomain i r := valid.2.2 hx
    have ne : x ≠ 0 := by
      have hn : lead i (coord.symm x) ≠ 0 := inside.1
      rintro rfl
      cases i <;> simp [lead] at hn
    let t := coneSite P b (r • x) (smul_ne_zero hr.ne' ne) inside.2
    obtain ⟨q,hq,_⟩ := t.data.self_of_nhds
    refine ⟨t.index.param q,?_,tipAt_cap b (side (coord.symm (r • x))) q⟩
    intro f g same
    have eq : lifted f b (r • x) = lifted g b (r • x) := site_read_point t q hq f g same
    change r^(1:ℝ) • lifted f b (0 + r • x) = r^(1:ℝ) • lifted g b (0 + r • x)
    rw [zero_add,eq]
  | flat _ =>
    have inside : x ∈ flatDomain P := valid.2.2 hx
    have reg : quotientPoint (wrap x) ∈ regular := inside.1
    have ext : windowParam (wrap x) (center (wrap x) reg) ∈ exterior P.S := by
      intro b hit
      have lt := inside.2 b
      rw [← center_eq (wrap x) reg] at lt
      exact lt.not_ge hit.2
    refine ⟨windowParam (wrap x) (center (wrap x) reg),?_,ext⟩
    apply site_read_point (outerSite P x reg ext) (center (wrap x) reg)
    change coord.symm (x-x) = 0
    rw [sub_self,map_zero]

theorem patch_point_exists (valid : A.valid P y δ) (hx : x ∈ ball A.center δ) :
    ∃ z : Resolved, (∀ f g : OneForm, f z = g z → A.read P 1 f x = A.read P 1 g x) ∧
      PatchAt P A z :=
  patch_point_closed valid (ball_subset_closedBall hx)

end Ricci5.Kummer.RealGeometry
