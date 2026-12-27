import Ricci5.KummerMarkedSites

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exact core, including its boundary, is disjoint from the flat
exterior. In particular an admissible window point cannot be the center
of a cap solution patch. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight Concentration

theorem no_core_exterior {P : BackgroundScale} {b : Tip} {i : Bool}
    {f : affineDomain} {z : C2} (eq : CapHodgeScale.linear P.a z = f.val)
    (core : P.a^2 * radiusSq z ≤ P.S) : chartParam b i f ∉ exterior P.S := by
  intro ext
  have far := exterior_cap_flat P.fit b i f ext
  rw [← eq,CapHodgeScale.linear_apply,CapScale.dilate_radius] at far
  linarith only [far,core,P.hS]

theorem no_cap_window {P : BackgroundScale} {t : Torus} {q : windowDomain t}
    {b : Tip} {i : Bool} {z : C2} (ext : windowParam t q ∈ exterior P.S)
    (cap : CapSite P (windowParam t q) b i z) : False := by
  obtain ⟨f,site,eq,core⟩ := cap
  rw [← site] at ext
  exact no_core_exterior eq core.le ext

end Ricci5.Kummer.RealGeometry
