import Ricci5.KummerCoreCenter
import Ricci5.KummerCoreOtherSide
import Ricci5.KummerCoreConeSite
import Ricci5.KummerCoreSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A valid patch at the first endpoint has only three possibilities.
The two nontrivial cases retain the actual affine coordinate or the
normalized cone lift, including its sign, at the endpoint. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine

def CoreOverlap (P : BackgroundScale) (b : Tip) (i : Bool) (v : C2) :
    SchauderPatch → Prop
  | .flat _ => False
  | .cap c k q => c = b ∧ k ≠ i ∧ v.1 ≠ 0 ∧ q = affineChange v
  | .cone c k r q => c = b ∧ P.a ≤ r ∧ r < coreRadius ∧ flatNorm q = 1 ∧
      1/2 ≤ ‖lead k q‖ ∧ lead i q ≠ 0 ∧ v = encodeFlat i ((r/P.a) • q)

theorem core_cases {P : BackgroundScale} {b : Tip} {i : Bool} {a : C2}
    {x : E} {δ h : ℝ} {p : Resolved → SchauderPatch} (valid : ∀ y, (p y).valid P y δ)
    (ad : Admissible P h (.core b i a)) (hx : x ∈ closedBall (0:E) h) :
    ∃ f : affineDomain, CapHodgeScale.linear P.a (CenteredCap.location a x) = f.val ∧
      (p (chartParam b i f) = .cap b i (CenteredCap.location a x) ∨
        CoreOverlap P b i (CenteredCap.location a x) (p (chartParam b i f))) := by
  obtain ⟨y,f,rfl,eq,no,unique⟩ := core_center ad hx
  refine ⟨f,eq,?_⟩
  have good := valid (chartParam b i f)
  cases e : p (chartParam b i f) with
  | flat z =>
    rw [e] at good
    exact (no good.1.2.2).elim
  | cap c k q =>
    rw [e] at good
    obtain ⟨tip,same⟩ := unique c k q good.1
    subst c
    by_cases side : k = i
    · have center := same side
      rw [center,side]
      exact Or.inl rfl
    exact Or.inr ⟨rfl,side,core_other_side eq good.1 side⟩
  | cone c k r q =>
    rw [e] at good
    have site := good.1.1
    obtain ⟨tip,nz,center⟩ := core_cone_site eq site
    exact Or.inr ⟨tip,good.1.2.1,good.1.2.2,site.2.1,site.2.2.1,nz,center⟩

end Ricci5.Kummer.RealGeometry
