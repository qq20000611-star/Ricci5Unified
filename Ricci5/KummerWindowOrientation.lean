import Ricci5.KummerTranslatedWindows
import Ricci5.KummerPhysicalExteriorEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A lift of the first point determines the same sign for both readings
in one window. This sign also fixes the direction of the displacement. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Schauder Concentration Concentration.Physical

theorem window_orientation {t : Torus} {x z : E} {q q' : windowDomain t} {y : Torus}
    (eq : q.val = complexCoordinates x) (eq' : q'.val = complexCoordinates z)
    (hy : quotientPoint y = blowdown (windowParam t q)) :
    ∃ e : ℝ, |e| = 1 ∧ ∀ u : OneForm, ∀ j : I,
      windowReal t u j x = e * onTorus u y j ∧
      windowReal t u j z = e * onTorus u (y + wrap (e • (z-x))) j := by
  have hx : complexCoordinates x ∈ windowDomain t := eq ▸ q.property
  have hz : complexCoordinates z ∈ windowDomain t := eq' ▸ q'.property
  have atX (u : OneForm) (j : I) : windowReal t u j x = onTorus u (torusPoint t x) j :=
    windowReal_at_torusPoint t u j x hx
  have atZ (u : OneForm) (j : I) : windowReal t u j z = onTorus u (torusPoint t z) j :=
    windowReal_at_torusPoint t u j z hz
  have shift : torusPoint t x + wrap (z-x) = torusPoint t z := by
    rw [torusPoint,torusPoint,FlatHodge.wrap_sub]
    abel
  change quotientPoint y = quotientPoint (t + periods q.val) at hy
  rw [eq,periods_complexCoordinates] at hy
  rcases (Quotient.exact hy : signSetoid.r y (torusPoint t x)) with e | e
  · refine ⟨1,abs_one,fun u j => ?_⟩
    rw [e,one_smul,shift,one_mul,one_mul]
    exact ⟨atX u j,atZ u j⟩
  · have rev : -torusPoint t x + wrap (-(z-x)) = -torusPoint t z := by
      rw [wrap_neg,← shift]
      abel
    refine ⟨-1,by norm_num,fun u j => ?_⟩
    rw [e,neg_one_smul,rev,onTorus_odd u _ (torusPoint_regular t hx),
      onTorus_odd u _ (torusPoint_regular t hz)]
    simpa only [Pi.neg_apply,neg_one_mul,neg_neg] using And.intro (atX u j) (atZ u j)

end Ricci5.Kummer.RealGeometry
