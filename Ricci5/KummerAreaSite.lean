import Ricci5.KummerPatchRadius
import Ricci5.KummerAreaCapSite
import Ricci5.KummerAreaConeSite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A fixed atlas for backgrounds with the same cutoff. On every open
patch the actual metric and covector normalizations recover a single
physical parametrization of the deformed background. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open FlatHodge hiding OneForm

theorem area_site {P Q : BackgroundScale} {δ : ℝ} {y : Resolved}
    {A : SchauderPatch} {x : R} (hs : Q.S = P.S) (valid : A.valid P y δ)
    (hx : x ∈ ball A.center δ) (pos : ∀ᶠ t in 𝓝 x, (areaMatrix P Q A t).PosDef) :
    Nonempty (RoughSite Q (fun t => (A.scale P)^2 • areaMatrix P Q A t)
      (fun f => A.read P 1 f) x) := by
  cases A with
  | cap b i z => exact area_cap_site valid hx pos
  | cone b i r z => exact area_cone_site valid hx pos
  | flat a =>
    have inside : x ∈ flatDomain P := valid.2.2 (ball_subset_closedBall hx)
    have reg : quotientPoint (wrap x) ∈ regular := inside.1
    have ext : windowParam (wrap x) (center (wrap x) reg) ∈ exterior Q.S := by
      rw [hs]
      intro b hit
      have lt := inside.2 b
      rw [← center_eq (wrap x) reg] at lt
      exact lt.not_ge hit.2
    simp only [SchauderPatch.scale,one_pow,one_smul]
    exact ⟨outerSite Q x reg ext⟩

end Ricci5.Kummer.RealGeometry
