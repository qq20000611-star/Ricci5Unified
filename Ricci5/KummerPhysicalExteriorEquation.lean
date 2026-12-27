import Ricci5.KummerPhysicalSequence
import Ricci5.KummerExteriorWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exterior lift of the same one-form on K3. The torus coefficients
are read at the centre of the regular chart. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm

def onTorus (u : OneForm) (t : Torus) : R := coeff (torusCoeffs u t)
def onCover (u : OneForm) (x : R) : R := onTorus u (wrap x)

theorem onTorus_odd (u : OneForm) (t : Torus) (ht : t∈regularPart) :
    onTorus u (-t) = -onTorus u t := by
  rw [onTorus,torus_coeffs_odd u (regular_of_not_half ht),onTorus]
  funext j
  fin_cases j <;> simp [coeff]

def center (t : Torus) (h : quotientPoint t∈regular) : windowDomain t := ⟨0,window_origin h⟩

theorem center_eq (t : Torus) (h : quotientPoint t∈regular) :
    blowdown (windowParam t (center t h)) = quotientPoint t := by
  change quotientPoint (t+periods 0)=quotientPoint t
  rw [map_zero,add_zero]

def windowTangent (t : Torus) (q : windowDomain t) : C2 → SurfaceTangent (windowParam t q) :=
  ((ChartIndex.window t).atParam q).components.symm

theorem window_surj (t : Torus) (q : windowDomain t) : Surjective (windowTangent t q) :=
  ((ChartIndex.window t).atParam q).components.symm.surjective

theorem window_eval (u : OneForm) (t : Torus) (h : quotientPoint t ∈ regular) (v : C2) :
    onTorus u t ⬝ᵥ coord v =
      (u (windowParam t (center t h)) (windowTangent t (center t h) v)).re := by
  rw [onTorus,coeff_apply,torusCoeffs]
  have eq : representative u (.window t) 0 = chartCoeffs ((ChartIndex.window t).atParam (center t h))
      (u (windowParam t (center t h))) := representative_at u (.window t) (center t h)
  rw [eq]
  exact congrArg Complex.re (chart_eval ((ChartIndex.window t).atParam (center t h)) (u _) v)

structure ExteriorEquation (P : BackgroundScale) (H : Energy) (u f : OneForm)
    (m : R → Mat) : Prop where
  metric : ∀ (x : R) (h : quotientPoint (wrap x)∈regular),
    windowParam (wrap x) (center (wrap x) h) ∈ exterior P.S →
    Represents H (windowTangent (wrap x) (center (wrap x) h)) (m x)
  equation : ∀ (x : R) (h : quotientPoint (wrap x)∈regular),
    windowParam (wrap x) (center (wrap x) h) ∈ exterior P.S →
    roughOne m (onCover u) x = onCover f x

variable {P : BackgroundScale} {H : Energy} {u f : OneForm} {m : R → Mat} {ν : ℝ}

theorem ExteriorEquation.size_eq (h : ExteriorEquation P H u f m)
    (w : OneForm) {x : R} {y : Resolved} (site : FlatSite P y (wrap x)) :
    size P ν H w y = Exterior.factor P.a ν (wrap x) * Dilation.dualLength (m x) (onCover w x) := by
  obtain ⟨hy,reg,ext⟩ := site
  have eq := center_eq (wrap x) reg
  have ey := eq_of_regular_blowdown (eq.symm ▸ reg) (eq.trans hy)
  subst y
  have M := h.metric x reg ext
  rw [size,fourth,eq,M.length_eq (window_surj _ _) (window_eval w _ reg)]
  rfl

end Physical
end Ricci5.Kummer.Concentration
