import Ricci5.KummerPeriodDirections
import Ricci5.KummerIndependentGram

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Integrals of the re-framed closed forms themselves, using the fixed
exceptional charts and the canonical reference measure on the resolution. -/
noncomputable section
open Matrix Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def axisDensity (M : IndependentMarking) (v : Period) (b : Tip) (side : Bool) (s : ℂ) :=
  let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s
  M.form (axis v) (exceptionalLine b side s) (L (1:ℂ)) (L Complex.I)

theorem axis_period (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (v : Period) (b : Tip) (side : Bool) :
    (∫ z : ℂ, M.axisDensity v b side z) = v ⬝ᵥ p b := by
  have e (k) := (M.period b side k).symm.trans ((h b).2.2.2 side k)
  have d : (star (M.tip b).rotation * axis v * (M.tip b).rotation).imI *
      (Real.pi*(M.tip b).scale.a^2) = v ⬝ᵥ p b := by
    rw [axis_coord,Finset.sum_mul,dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,e]
  rw [←d,←bolt_integral (M.tip b).scale _ b side]
  apply integral_congr_ae
  filter_upwards with z
  let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) z
  have he := M.form_agrees (e:=axis v) rfl (.cap b side) (boltParameter z)
    (mem_univ _) (L (1:ℂ)) (L Complex.I)
  exact he.trans ((M.tip b).form_on_bolt (e:=axis v) rfl b side z _ _)

theorem active_form (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) {e : ℍ} (he : e.re = 0) (v w : SurfaceTangent y) :
    M.form e y v w = (M.tip (index F.index)).form e y v w := by
  rw [M.form_in_frame he F hf, (M.tip _).form_in_frame he F (M.active _ _ hf)]
  rfl

theorem axis_linear (M : IndependentMarking) (u : Period) (y : Resolved)
    (v w : SurfaceTangent y) :
    M.form (axis u) y v w = ∑ i, u i * M.form (component i) y v w := by
  let F := M.atlas.frame y
  have hf := M.atlas.frame_active y
  rw [M.active_form F hf (e:=axis u) rfl,Fin.sum_univ_three,
    M.active_form F hf (e:=component 0) rfl,M.active_form F hf (e:=component 1) rfl,
    M.active_form F hf (e:=component 2) rfl]
  exact (M.tip _).linear (e:=axis u) rfl y v w

def axisSquare (M : IndependentMarking) (y : Resolved) (e : ℍ) : ℝ :=
  let F := M.atlas.frame y
  pf (fun u v => M.form e y (F.components.symm u) (F.components.symm v)) oriented /
    Complex.normSq F.index.areaCoefficient

def axisGram (M : IndependentMarking) (A : Mat) (y : Resolved) : Mat :=
  fun i j => (M.axisSquare y (axis (A i) + axis (A j)) -
    M.axisSquare y (axis (A i)) - M.axisSquare y (axis (A j))) / 2

theorem axis_gram (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) (y : Resolved) :
    M.axisGram A y = A * M.wedgeDensity y * Aᵀ := by
  let F := M.atlas.frame y
  let b := index F.index
  let m := M.tip b
  have hf := M.atlas.frame_active y
  have sq (e : ℍ) (he : e.re = 0) :
      M.axisSquare y e = Quaternion.normSq e +
        (m.scale.relativeDensity y-1)*(star m.rotation*e*m.rotation).imI^2 := by
    rw [← m.squareInFrame_eq F (M.active _ b hf) e he]
    simp only [axisSquare,Marking.squareInFrame,M.active_form F hf he]
    rfl
  have coord (i : Fin 3) : (star m.rotation * component i * m.rotation).imI = unitCoord (p b) i := by
    have e := (M.period b true i).symm.trans ((h b).2.2.2 true i)
    rw [(h b).2.1] at e
    exact (eq_div_iff (show magnitude (p b) ≠ 0 by
      rw [← (h b).2.1]; exact (mul_pos Real.pi_pos (sq_pos_of_pos (M.tip b).scale.ha)).ne')).mpr e
  rw [wedgeDensity,M.frame_raw h F hf]
  funext i j
  have am := axis_mixed m.rotation (m.scale.relativeDensity y) A i j
  simp only [coord] at am
  rw [axisGram,sq _ (by simp [axis,imaginary]),sq _ rfl,sq _ rfl]
  exact am

theorem axis_integral (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) (i j : Fin 3) :
    Integrable (fun y => M.axisGram A y i j) flatMeasure ∧
    (∫ y, M.axisGram A y i j ∂flatMeasure) = (A * intersection p * Aᵀ) i j := by
  have inner (k l : Fin 3) (_ : l ∈ Finset.univ) :
      Integrable (fun y => A i l * M.wedgeDensity y l k) flatMeasure :=
    (M.wedge_integral h l k).1.const_mul _
  have outer (k : Fin 3) (_ : k ∈ Finset.univ) :
      Integrable (fun y => (∑ l, A i l * M.wedgeDensity y l k) * Aᵀ k j) flatMeasure :=
    (integrable_finsetSum _ (inner k)).mul_const _
  simp only [M.axis_gram h,Matrix.mul_apply]
  refine ⟨integrable_finsetSum _ outer,?_⟩
  simp only [integral_finsetSum _ outer,integral_mul_const,integral_finsetSum _ (inner _),
    integral_const_mul,(M.wedge_integral h _ _).2]

end Ricci5.Kummer.Forms.IndependentMarking
